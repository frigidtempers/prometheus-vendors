#!/usr/bin/env python3
"""
Vendor restock roller for Discord.

Reads vendors.yaml, works out which vendors are due to restock today,
rolls their stock, and posts it to each vendor's Discord channel or
forum post through a webhook.

Usage:
  python roll_vendors.py                  # roll every vendor due today
  python roll_vendors.py --vendor all     # roll every vendor now
  python roll_vendors.py --vendor jacks_shack --force
  python roll_vendors.py --vendor all --dry-run   # print, don't post
"""
import argparse
import ast
import datetime as dt
import json
import operator
import os
import random
import re
import sys
import urllib.error
import urllib.request
from zoneinfo import ZoneInfo

import yaml

HERE = os.path.dirname(os.path.abspath(__file__))
CONFIG_PATH = os.path.join(HERE, "vendors.yaml")
STATE_PATH = os.path.join(HERE, "state.json")
USER_AGENT = "DiscordBot (vendor-restock, 1.0)"
WEEKDAYS = ["monday", "tuesday", "wednesday", "thursday", "friday", "saturday", "sunday"]
MAX_MESSAGE = 1900  # Discord's limit is 2000; leave some room


# ---------------------------------------------------------------- dice

_DICE = re.compile(r"(\d*)\s*[dD]\s*(\d*)")
_OPS = {ast.Add: operator.add, ast.Sub: operator.sub,
        ast.Mult: operator.mul, ast.FloorDiv: operator.floordiv,
        ast.Div: operator.floordiv}


def roll(expr):
    """Roll a dice expression such as '2D', '1D3+1', '2D6*1000+1D1000' or '5'.
    'D' alone means D6, as in Traveller."""
    if isinstance(expr, (int, float)):
        return int(expr)
    text = str(expr).strip()

    def repl(m):
        n = int(m.group(1) or 1)
        sides = int(m.group(2) or 6)
        return str(sum(random.randint(1, sides) for _ in range(n)))

    text = _DICE.sub(repl, text)
    return int(_safe_eval(ast.parse(text, mode="eval").body))


def _safe_eval(node):
    if isinstance(node, ast.Constant) and isinstance(node.value, (int, float)):
        return node.value
    if isinstance(node, ast.BinOp) and type(node.op) in _OPS:
        return _OPS[type(node.op)](_safe_eval(node.left), _safe_eval(node.right))
    if isinstance(node, ast.UnaryOp) and isinstance(node.op, ast.USub):
        return -_safe_eval(node.operand)
    raise ValueError("Unsupported dice expression")


# ---------------------------------------------------------------- stock

def weighted_sample(pool, count):
    """Pick `count` different items from the pool, favouring higher weights."""
    items = [dict(i) if isinstance(i, dict) else {"name": str(i)} for i in pool]
    chosen = []
    while items and len(chosen) < count:
        total = sum(float(i.get("weight", 1)) for i in items)
        pick = random.uniform(0, total)
        run = 0.0
        for idx, item in enumerate(items):
            run += float(item.get("weight", 1))
            if pick <= run:
                chosen.append(items.pop(idx))
                break
    return chosen


# ---------------------------------------------------------------- availability
# Central Supply Catalogue (Update 2023) p.4-6: Equipment Availability and the
# Black Market. Traveller Core Rulebook p.255: Law Levels.

CATEGORY = {  # category: (black market DM, black market price multiplier)
    "1": (4, 2), "2": (2, 3), "3": (0, 5), "4": (-2, 10), "5": (-4, 20), "P": (-6, 20),
}

# The lowest Law Level at which each category is no longer sold legally, read from
# the Core Rulebook's Law Level table. Any item can override it with banned_at.
#   1 (melee, stunners, archaic): bladed weapons and stunners go at Law 8
#   2 (pistols, rifles, shotguns): all firearms but shotguns go at Law 6
#   3 (automatic weapons, cloth armour, specialised ammunition): Law 4
#   4 (military weapons, gauss, combat armour): Law 3
#   5 (battle dress, plasma and fusion): Law 1
#   P (prohibited): never sold legally
BANNED_AT = {"1": 8, "2": 6, "3": 4, "4": 3, "5": 1, "P": 0}

CONFIG = {}  # filled in by main(); holds the world block


def world_settings(market):
    """The world block from the top of vendors.yaml, overridden by the vendor's market."""
    w = dict(CONFIG.get("world", {}) or {})
    for key in ("tl", "starport", "population", "trade_codes"):
        if key in market:
            w[key] = market[key]
    if "world_tl" in market:
        w["tl"] = market["world_tl"]
    return w


def world_dm(w):
    """Availability table: starport, trade code and population DMs."""
    dm = 0
    port = str(w.get("starport", "")).upper()
    if port in ("A", "B"):
        dm += 1
    elif port == "X":
        dm -= 4
    codes = {str(c).capitalize() for c in (w.get("trade_codes") or [])}
    if codes & {"Hi", "Ht", "In", "Ri"}:
        dm += 2
    if codes & {"Lt", "Na", "Ni", "Po"}:
        dm -= 2
    pop = w.get("population")
    if pop not in (None, ""):
        pop = int(pop)
        if 1 <= pop <= 2:
            dm -= 2
        elif 3 <= pop <= 5:
            dm -= 1
        elif pop == 9:
            dm += 1
        elif pop >= 10:
            dm += 2
    return dm


def law_dm(law):
    law = int(law)
    if law <= 0:
        return 2
    if law <= 3:
        return 1
    if law <= 6:
        return 0
    if law <= 9:
        return -1
    return -2


def tl_dm(item_tl, world_tl):
    """Availability table TL modifiers. The CSC lists "TL greater than the
    world's" (-1), "3-4 above" (-1), "5-9 above" (-2) and "10+ above" (-4);
    this reads them as cumulative steps: +1-2: -1, +3-4: -2, +5-9: -3, +10: -5."""
    diff = int(item_tl) - int(world_tl)
    if diff <= 0:
        return 0
    if diff <= 2:
        return -1
    if diff <= 4:
        return -2
    if diff <= 9:
        return -3
    return -5


def item_dm(item, w):
    dm = tl_dm(item.get("tl", 0), w.get("tl", 10)) + int(item.get("fiat", 0))
    if item.get("military"):
        dm -= 2
    if item.get("specialised"):
        dm -= 1
    return dm


def offer(total, market):
    """An Average (8+) check. Missing by 1 or 2 still finds a seller, but only at
    double or triple price (the CSC's "willing to pay double/triple" DMs)."""
    if total >= 8:
        return True, 1
    if market.get("premium", True) and total == 7:
        return True, 2
    if market.get("premium", True) and total == 6:
        return True, 3
    return False, 0


def is_legal(item, law):
    cat = item.get("category")
    if cat in (None, ""):
        return True
    banned = item.get("banned_at", BANNED_AT[str(cat).upper()])
    return int(law) < int(banned)


def needs_roll(item, w, market):
    """The CSC rolls Availability only for unusual, dangerous or expensive items.
    Here: anything with a category of 3 or worse, military or specialised, above
    the world's TL, given a fiat DM, or costing at least roll_over_price."""
    if item.get("always_available"):
        return False
    cat = str(item.get("category", "")).upper()
    if cat in ("3", "4", "5", "P") or item.get("military") or item.get("specialised") or item.get("fiat"):
        return True
    if int(item.get("tl", 0)) > int(w.get("tl", 10)):
        return True
    price = item.get("price")
    return price is not None and float(price) >= float(market.get("roll_over_price", 1000))


def legal_availability(item, market):
    """2D + dealer's Broker + world DMs + item DMs, 8+. Illegal items are never stocked."""
    w = world_settings(market)
    if not is_legal(item, market.get("law_level", 0)):
        return False, 0
    if not needs_roll(item, w, market):
        return True, 1
    total = (roll("2D") + int(market.get("broker", 1)) + world_dm(w) + item_dm(item, w)
             + int(market.get("other_dm", 0)))
    return offer(total, market)


def black_market_availability(item, market):
    """2D + dealer's Streetwise + world DMs + Law Level DM + category DM + item DMs, 8+."""
    w = world_settings(market)
    cat = str(item.get("category", "3")).upper()
    total = (roll("2D") + int(market.get("streetwise", 2)) + world_dm(w)
             + law_dm(market.get("law_level", 0)) + CATEGORY[cat][0] + item_dm(item, w)
             + int(market.get("other_dm", 0)))
    return offer(total, market)


# kept for anything that still calls the old name
def availability(item, market):
    return black_market_availability(item, market)


def price_text(item, premium, market, black_market):
    """Returns (price, scarce note)."""
    note = f" *(scarce: x{premium})*" if premium > 1 else ""
    if item.get("price_text"):
        text = str(item["price_text"])
        m = re.search(r"x\s*(\d+(?:\.\d+)?)", text)
        if m and premium > 1:   # "magazine cost x4" at triple price -> "magazine cost x12"
            text = text[:m.start()] + f"x{float(m.group(1)) * premium:g}" + text[m.end():]
        return text, note
    if item.get("price") in (None, ""):
        return "", note
    mult = premium * float(market.get("price_multiplier", 1))
    if black_market:
        mult *= CATEGORY[str(item.get("category", "3")).upper()][1]
    return f"{int(round(float(item['price']) * mult)):,}Cr", note


def stock_line(item, premium, market, black_market, show_qty=True, show_price=True):
    qty = max(1, roll(item.get("qty", 1)))
    line = f"{item['name']} x{qty}" if show_qty else item["name"]
    if show_price:
        price, note = price_text(item, premium, market, black_market)
        if price:
            each = " each" if qty > 1 and show_qty and not item.get("price_text") else ""
            line += f" - {price}{each}"
        line += note
    return line


def roll_market_section(section, market, black_market):
    """Roll every pool item for Availability, then show up to `count` of those found
    (weights favour items when there are more finds than room)."""
    found = []
    for raw in section.get("pool", []) or []:
        item = dict(raw) if isinstance(raw, dict) else {"name": str(raw)}
        check = black_market_availability if black_market else legal_availability
        ok, premium = check(item, market)
        if ok:
            item["_premium"] = premium
            found.append(item)
    limit = section.get("count", section.get("max"))
    if limit not in (None, ""):
        found = weighted_sample(found, max(0, roll(limit)))
    show_price = section.get("show_prices", market.get("show_prices", True))
    show_qty = section.get("show_quantity", True)
    always = [dict(i) if isinstance(i, dict) else {"name": str(i)} for i in section.get("always", []) or []]
    lines = [stock_line(i, 1, market, black_market, show_qty, show_price) for i in always]
    lines += [stock_line(i, i["_premium"], market, black_market, show_qty, show_price) for i in found]
    return lines


def roll_black_market(section, market):
    return roll_market_section(section, market, True)


def roll_section(section, vendor=None):
    market = (vendor or {}).get("market", {}) or {}
    if section.get("mode") == "black_market":
        return roll_market_section(section, market, True)
    if section.get("mode") == "availability":
        return roll_market_section(section, market, False)
    lines = []
    always = section.get("always", []) or []
    pool = section.get("pool", []) or []
    count = max(0, roll(section.get("count", 0))) if pool else 0
    picked = [dict(i) if isinstance(i, dict) else {"name": str(i)} for i in always]
    picked += weighted_sample(pool, count)
    show_qty = section.get("show_quantity", True)
    for item in picked:
        name = item["name"]
        if show_qty:
            qty = max(1, roll(item.get("qty", 1)))
            lines.append(f"{name} x{qty}")
        else:
            lines.append(name)
    return lines


def format_budget(vendor):
    budget = vendor.get("budget")
    if budget in (None, ""):
        return None
    label = vendor.get("budget_label", "Monthly Purchasing Budget")
    text = str(budget)
    if re.fullmatch(r"[\d\sdD+\-*/()]+", text) and re.search(r"\d", text):
        text = f"{roll(text):,}Cr"
    return f"*{label}:* {text}"


def build_message(vendor):
    parts = []
    if vendor.get("header"):
        parts.append(f"### {vendor['header'].strip()}")
    if vendor.get("notes"):
        parts.append(vendor["notes"].strip())
    label = f"**{vendor['stock_label']}**" if vendor.get("stock_label") else None
    for section in vendor.get("sections", []):
        lines = roll_section(section, vendor)
        if not lines:
            continue
        block = "\n".join(lines)
        if section.get("title"):
            block = f"*{section['title']}:*\n{block}"
        if label:
            block, label = f"{label}\n{block}", None
        parts.append(block)
    budget = format_budget(vendor)
    if budget:
        parts.append(budget)
    if vendor.get("footer"):
        parts.append(f"-# {vendor['footer'].strip()}")
    return parts


def split_message(parts):
    """Join parts with blank lines, splitting into several messages if needed."""
    messages, current = [], ""
    for part in parts:
        candidate = f"{current}\n\n{part}" if current else part
        if len(candidate) > MAX_MESSAGE and current:
            messages.append(current)
            current = part
        else:
            current = candidate
    if current:
        messages.append(current)
    return messages


# ---------------------------------------------------------------- schedule

def is_due(vendor, today):
    reset = str(vendor.get("reset", "static")).lower()
    if reset == "weekly":
        day = str(vendor.get("reset_day", "monday")).lower()
        return WEEKDAYS[today.weekday()] == day
    if reset == "monthly":
        day = int(vendor.get("reset_day", 1))
        next_day = today + dt.timedelta(days=1)
        last_of_month = next_day.month != today.month
        return today.day == day or (last_of_month and day > today.day)
    if reset == "daily":
        return True
    return False  # static vendors only post when run by hand


# ---------------------------------------------------------------- discord

def webhook_url(vendor, secrets):
    name = vendor.get("webhook_secret", "")
    return secrets.get(name) or os.environ.get(name, "")


def discord_request(method, url, payload=None):
    data = json.dumps(payload).encode() if payload is not None else None
    req = urllib.request.Request(url, data=data, method=method, headers={
        "Content-Type": "application/json", "User-Agent": USER_AGENT})
    try:
        with urllib.request.urlopen(req, timeout=30) as resp:
            body = resp.read().decode()
            return json.loads(body) if body else {}
    except urllib.error.HTTPError as e:
        detail = e.read().decode(errors="replace")
        raise RuntimeError(f"Discord returned {e.code}: {detail}") from None


def with_thread(url, vendor, extra=""):
    params = []
    if vendor.get("thread_id"):
        params.append(f"thread_id={vendor['thread_id']}")
    if extra:
        params.append(extra)
    return url + ("?" + "&".join(params) if params else "")


def post_vendor(vendor, messages, url, previous_ids):
    if vendor.get("delete_previous") and previous_ids:
        for mid in previous_ids:
            try:
                discord_request("DELETE", with_thread(f"{url}/messages/{mid}", vendor))
            except RuntimeError as e:
                print(f"  (could not delete old message {mid}: {e})")
    ids = []
    for i, content in enumerate(messages):
        payload = {"content": content, "allowed_mentions": {"parse": []}}
        if vendor.get("username"):
            payload["username"] = vendor["username"]
        if vendor.get("avatar_url"):
            payload["avatar_url"] = vendor["avatar_url"]
        if vendor.get("image_url") and i == len(messages) - 1:
            payload["embeds"] = [{"image": {"url": vendor["image_url"]}}]
        result = discord_request("POST", with_thread(url, vendor, "wait=true"), payload)
        ids.append(result.get("id"))
    return [i for i in ids if i]


# ---------------------------------------------------------------- main

def wait_for_restock_time(config, tz):
    """GitHub's scheduler only speaks UTC and often starts late, so the workflow is
    started a little before the restock time and waits here for it."""
    import time
    hh, mm = (int(x) for x in str(config.get("restock_time", "08:00")).split(":"))
    now = dt.datetime.now(tz)
    target = now.replace(hour=hh, minute=mm, second=0, microsecond=0)
    seconds = (target - now).total_seconds()
    if 0 < seconds <= 3 * 3600:
        print(f"Waiting {int(seconds // 60)} min for the {hh:02d}:{mm:02d} restock ({tz.key})")
        time.sleep(seconds)
    elif seconds > 3 * 3600:
        sys.exit(f"Too early: it is {now:%H:%M} and the restock is at {hh:02d}:{mm:02d}")


def load_json(path, default):
    try:
        with open(path) as f:
            return json.load(f)
    except (FileNotFoundError, json.JSONDecodeError):
        return default


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--vendor", default="", help="vendor id, or 'all'. Blank = vendors due today")
    ap.add_argument("--force", action="store_true", help="roll even if already rolled today")
    ap.add_argument("--dry-run", action="store_true", help="print the stock instead of posting")
    ap.add_argument("--wait", action="store_true",
                    help="scheduled runs: if it is earlier than restock_time, wait for it first")
    args = ap.parse_args()

    with open(CONFIG_PATH) as f:
        config = yaml.safe_load(f)
    CONFIG.update(config)
    tz = ZoneInfo(config.get("timezone", "UTC"))
    if args.wait:
        wait_for_restock_time(config, tz)
    today = dt.datetime.now(tz).date()
    state = load_json(STATE_PATH, {})
    secrets = json.loads(os.environ.get("SECRETS_JSON", "{}") or "{}")

    vendors = config.get("vendors", {})
    if args.vendor and args.vendor != "all":
        if args.vendor not in vendors:
            sys.exit(f"Unknown vendor '{args.vendor}'. Options: {', '.join(vendors)}")
        selected = {args.vendor: vendors[args.vendor]}
        manual = True
    else:
        selected = vendors
        manual = args.vendor == "all"

    failures = 0
    for vid, vendor in selected.items():
        if not vendor.get("enabled", True):
            continue
        if not manual and not is_due(vendor, today):
            continue
        last = state.get(vid, {}).get("last_rolled")
        if last == today.isoformat() and not (args.force or args.dry_run):
            print(f"{vid}: already rolled today, skipping (use --force to reroll)")
            continue

        messages = split_message(build_message(vendor))
        print(f"\n=== {vendor.get('name', vid)} ===")
        for m in messages:
            print(m, "\n")
        if args.dry_run:
            continue

        url = webhook_url(vendor, secrets)
        if not url:
            print(f"{vid}: no webhook found in secret '{vendor.get('webhook_secret')}', skipping")
            failures += 1
            continue
        try:
            ids = post_vendor(vendor, messages, url, state.get(vid, {}).get("message_ids", []))
            state[vid] = {"last_rolled": today.isoformat(), "message_ids": ids}
            print(f"{vid}: posted")
        except RuntimeError as e:
            print(f"{vid}: FAILED - {e}")
            failures += 1

    if not args.dry_run:
        with open(STATE_PATH, "w") as f:
            json.dump(state, f, indent=2, sort_keys=True)
    sys.exit(1 if failures else 0)


if __name__ == "__main__":
    main()
