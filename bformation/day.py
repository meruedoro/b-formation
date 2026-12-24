"""The 24 positions as the 24 hours of a day Exact fractions.

  A tour is one day        24 shots; the 25th step lands on the first shot again, like the next midnight.
  An address is a time     address value - 24 = the fraction of the day passed: 24.12 = 12:00, 24.10.12 = 10:30.
                           Each level splits the one above into 24: 1 h, 2.5 min, 6.25 s, 0.26 s, ...
                           Only times whose fraction of the day has no prime factor but 2 and 3 in its denominator
                           have a finite address: every 5th minute does, 10:01 does not (60 has the factor 5).
  No fixed hour step       no rotation of the cube, repeated, visits more than 4 positions before returning,
                           so every hour of a day needs a different turn. A day can repeat a rhythm only as
                           3 x 8 or 2 x 12 steps (rhythm_tours)."""
from fractions import Fraction as F
from collections import Counter
from .geometry import TURNS, START, turn, positions

DAY_SECONDS = 24 * 3600


def time_of_address(digits):
    """(hours, minutes, seconds) of the address 24.d1d2...: value - 24 = fraction of the day. Seconds exact."""
    frac = sum(F(d, 24 ** (i + 1)) for i, d in enumerate(digits))
    total = frac * DAY_SECONDS
    h = int(total // 3600)
    m = int((total - 3600 * h) // 60)
    return h, m, total - 3600 * h - 60 * m


def clock_text(digits):
    h, m, s = time_of_address(digits)
    whole = int(s)
    rest = s - whole
    tail = "" if rest == 0 else f"{float(rest):.3f}"[1:]
    return f"{h:02d}:{m:02d}:{whole:02d}{tail}"


def address_of_time(h, m, s=0, max_digits=12):
    """Digits of the address for a time of day, and whether it ends (finite) within max_digits."""
    x = F(h * 3600 + m * 60, DAY_SECONDS) + F(s) / DAY_SECONDS
    digits = []
    for _ in range(max_digits):
        x *= 24
        d = int(x)
        digits.append(d)
        x -= d
        if x == 0:
            return digits, True
    return digits, False


def has_finite_address(h, m, s=0):
    """True when the fraction of the day has no prime factor but 2 and 3 in its denominator."""
    q = (F(h * 3600 + m * 60, DAY_SECONDS) + F(s) / DAY_SECONDS).denominator
    for p in (2, 3):
        while q % p == 0:
            q //= p
    return q == 1


def rotation_orders():
    """How many steps each of the 24 rotations takes, repeated, to return: {steps: how many rotations}."""
    from .growth import _GROUP, _blade
    out = Counter()
    for G in _GROUP:
        s, n = START, 0
        while True:
            s = _blade(G, s)
            n += 1
            if s == START:
                break
        out[n] += 1
    return dict(sorted(out.items()))


def rhythm_tours(p, limit=None):
    """Closed rule tours from START whose 24 turns repeat one block of p turns (24/p times).
    Rule: never the same axis twice in a row, the closing turn included. Returns the blocks found."""
    if 24 % p:
        return []
    idx = {s: i for i, s in enumerate(positions())}
    states = positions()
    nxt = [[idx[turn(s, *t)] for t in TURNS] for s in states]
    s0 = idx[START]
    found = []

    def full(block):
        seq = block * (24 // p)
        if seq[-1][0] == seq[0][0]:
            return False
        s, seen = s0, {s0}
        for i, t in enumerate(seq):
            s = nxt[s][TURNS.index(t)]
            if i < 23:
                if s in seen:
                    return False
                seen.add(s)
        return s == s0

    def dfs(block, s, seen):
        if limit is not None and len(found) >= limit:
            return
        if len(block) == p:
            if full(block):
                found.append(tuple(block))
            return
        for t in TURNS:
            if block and t[0] == block[-1][0]:
                continue
            n = nxt[s][TURNS.index(t)]
            if n in seen:
                continue
            dfs(block + [t], n, seen | {n})
    dfs([], s0, {s0})
    return found
