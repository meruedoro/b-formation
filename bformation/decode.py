"""Exact decoding at r = 1/5, and where infinite addresses meet.

  Decoder      At r = 1/5, twice every bend-point coordinate is one of -3, -1, 0, 1, 3. Their remainders mod 5
               (2, 4, 0, 1, 3) all differ, so the remainder of the scaled point names the innermost bend point.
               Remove it, divide by 5, repeat: an exact point of known depth gives back its positions, innermost
               first. This works at 1/5 (and 1/n for n >= 7), not across the window; the projection proof
               (r <= 1/5) stays the general proof of distinct points. It recovers positions, not shot numbers:
               shot numbers need the tour.
  Meeting      At exactly r = 1/5 two different infinite addresses can meet: A, C, C, ... and B, D, D, ... both
               converge to (-1/8, 1/8, -3/2). At depth k they are still sqrt(0.5) / 5**(k-1) apart, never equal.
               Below 1/5 no two infinite addresses meet: the whole tail moves the point by at most
               4r/(1-r) times the first difference, which is < 1 for every r < 1/5."""
from fractions import Fraction as F
from .geometry import positions

R_DECODE = F(1, 5)
POSITIONS = positions()


def bend_point_exact(state):
    """1.5 * spine + 0.5 * bulge, as exact fractions."""
    d, b = state
    return tuple(F(3, 2) * d[i] + F(1, 2) * b[i] for i in range(3))


POINTS = [bend_point_exact(s) for s in POSITIONS]
_DOUBLED = [tuple(int(2 * c) for c in p) for p in POINTS]
_KEY = {tuple(c % 5 for c in v): i for i, v in enumerate(_DOUBLED)}
assert len(_KEY) == 24, "remainders mod 5 must name the 24 bend points"


def point_of(indices, r=R_DECODE):
    """Exact point of an address given as position indices (0-23 into positions()), outermost first."""
    r = F(r)
    p = [F(0)] * 3
    for lvl, i in enumerate(indices):
        for j in range(3):
            p[j] += r ** lvl * POINTS[i][j]
    return tuple(p)


def decode(point, depth):
    """Position indices (outermost first) of the depth-`depth` address at r = 1/5 that lands on `point`.
    Raises ValueError when no address of that depth lands exactly there."""
    if depth < 1:
        raise ValueError("depth must be at least 1")
    scale = 2 * 5 ** (depth - 1)
    v = [F(x) * scale for x in point]
    if any(x.denominator != 1 for x in v):
        raise ValueError("not a point of this depth at r = 1/5 (off the lattice)")
    v = [int(x) for x in v]
    out = []
    for _ in range(depth):
        key = tuple(c % 5 for c in v)
        if key not in _KEY:
            raise ValueError("not a point of this depth at r = 1/5 (no bend point has these remainders)")
        i = _KEY[key]
        out.append(i)
        v = [(a - b) // 5 for a, b in zip(v, _DOUBLED[i])]
    if any(v):
        raise ValueError("not a point of this depth at r = 1/5 (something is left after the outermost level)")
    return out[::-1]


def snap(point, depth):
    """Nearest point of the depth-`depth` lattice at r = 1/5 (for decimals such as bf address prints),
    and the largest coordinate change made."""
    step = F(1, 2 * 5 ** (depth - 1))
    snapped = tuple(round(F(x) / step) * step for x in point)
    return snapped, max(abs(F(x) - s) for x, s in zip(point, snapped))


def limit_point(head, tail, r=R_DECODE):
    """Exact limit of the infinite address head..., tail, tail, tail, ... (position indices)."""
    r = F(r)
    p = point_of(head, r)
    w = r ** len(head) / (1 - r)
    return tuple(p[j] + w * POINTS[tail][j] for j in range(3))


def tail_bound(r):
    """Largest shift of the whole tail, as a share of the first difference: 4r/(1-r)."""
    r = F(r)
    return 4 * r / (1 - r)


def limits_separated(r):
    """True when no two different infinite addresses can meet (r < 1/5); proven by the tail bound."""
    return tail_bound(r) < 1


def _index(p):
    return POINTS.index(tuple(F(x) for x in p))


H = F(1, 2)
MEETING_EXAMPLE = {
    "A": _index((-H, 0, -3 * H)), "B": _index((0, H, -3 * H)),
    "C": _index((3 * H, H, 0)), "D": _index((-H, -3 * H, 0)),
    "meet": (F(-1, 8), F(1, 8), F(-3, 2)),
}


def depth_gap(k, r=R_DECODE, example=MEETING_EXAMPLE):
    """Distance at depth k between A, C, ..., C and B, D, ..., D (k digits each)."""
    a = point_of([example["A"]] + [example["C"]] * (k - 1), r)
    b = point_of([example["B"]] + [example["D"]] * (k - 1), r)
    return float(sum((x - y) ** 2 for x, y in zip(a, b))) ** 0.5


def meeting_pairs(r=R_DECODE):
    """Ordered pairs (a, c, c, ...) and (b, d, d, ...) with a != b whose limits meet. 96 at 1/5, 0 below."""
    r = F(r)
    t = r / (1 - r)
    index = {p: i for i, p in enumerate(POINTS)}
    n = 0
    for a in range(24):
        for b in range(24):
            if a == b:
                continue
            for c in range(24):
                target = tuple((POINTS[a][j] - POINTS[b][j]) / t + POINTS[c][j] for j in range(3))
                if target in index:
                    n += 1
    return n
