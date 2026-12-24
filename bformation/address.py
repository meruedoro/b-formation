"""Addresses 24.d1d2d3..., points in space, overlap and capacity."""
import math

from .geometry import D_MIN, R_SEPARATE, R_FILL, positions, bend_point


def address_value(digits):
    """24.d1d2d3... with each digit 0..23."""
    assert all(0 <= d < 24 for d in digits)
    return 24 + sum(d * 24 ** -(i + 1) for i, d in enumerate(digits))


def address_to_point(digits, r, tours):
    """Point in space: sum over levels of r**level * bend_point(tour_of_level[digit]).
    tours: one tour's states (same order at every level) OR a list of tours, one per level.
    Whether every world uses the same turn order is an OPEN question; the default is not a decision."""
    per_level = isinstance(tours[0][0][0], (list, tuple))
    p = [0.0, 0.0, 0.0]
    for lvl, d in enumerate(digits):
        states = tours[lvl] if per_level else tours
        q = bend_point(states[d])
        for i in range(3): p[i] += r ** lvl * q[i]
    return tuple(p)


def first_divergence(a, b):
    """Level (1-based) of the first differing digit and the step gap at that level; None if equal prefix."""
    for i, (x, y) in enumerate(zip(a, b)):
        if x != y: return i + 1, abs(x - y)
    return None


def bounds(r):
    return {"outer_size": 1 / (1 - r), "dimension": math.log(24) / math.log(1 / r),
            "still_picture_separate": r < R_SEPARATE, "fills_volume": r >= R_FILL}


R_GUARANTEE_SIMPLE = 1 / 7   # first proof: one coordinate at a time (first difference >= 0.5; deeper levels shift it by at most 3r/(1-r))
R_GUARANTEE = 1 / 5          # sharp: for r <= 1/5, distinct addresses of equal length never land on one point, at any finite depth.
                             # Proof (exact, checks/scripts/bound.py): every nonzero first difference d1 has a linear
                             # map f with |f(d1)| >= max|f| / 4, while deeper levels shift f by less than max|f| * r/(1-r).
                             # Tight: colliding ratios -1 + 4r + ... + 4r^(k-1) = 0 fall toward 1/5 as depth k grows.
KNOWN_COLLIDING = (1 / 2, 1 / 3, 1 / 4, 2 / 3, 3 / 4)   # no other p/q with q <= 12 collides


def overlap_check(r, depth=2):
    """Do two different addresses land on one point? Counts distinct points by brute force (exact for depth <= 3)."""
    from fractions import Fraction
    from itertools import product
    fr = Fraction(r).limit_denominator(10 ** 6)
    V = [tuple(Fraction(int(round(c * 2)), 2) for c in bend_point(s)) for s in positions()]
    pts = {tuple(sum(fr ** k * V[i][j] for k, i in enumerate(d)) for j in range(3)) for d in product(range(24), repeat=depth)}
    return {"r": r, "depth": depth, "distinct": len(pts), "addresses": 24 ** depth,
            "collides": len(pts) < 24 ** depth, "guaranteed_all_depths": r <= R_GUARANTEE}


def capacity(r, k):
    """Addresses, information, spacing and outer size at depth k.
    inner_spacing: distance between neighbouring points inside one innermost world (D_MIN * r**(k-1)).
    It is not the smallest gap between any two points: worlds can sit closer together than that,
    and at ratios where overlap_check reports a collision two points coincide (gap 0)."""
    return {"addresses": 24 ** k, "bits": k * math.log2(24), "inner_spacing": D_MIN * r ** (k - 1),
            "outer_size": 1 / (1 - r), "guaranteed_distinct": r <= R_GUARANTEE}
