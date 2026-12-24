import itertools

from bformation.geometry import bend_point, D_MIN, R_SEPARATE, R_FILL
from bformation.tours import build_tour
from bformation.address import (address_value, address_to_point, first_divergence, bounds,
                                KNOWN_COLLIDING, overlap_check, capacity)


def test_address():
    assert address_value([]) == 24
    for n in (1, 3, 8):
        assert abs(address_value([23] * n) - (25 - 24 ** -n)) < 1e-12
    assert first_divergence([7, 1], [6, 1]) == (1, 1)
    assert first_divergence([7, 1], [7, 2]) == (2, 1)

def test_bounds():
    assert abs(R_SEPARATE - 0.18274) < 1e-4 and abs(R_FILL - 0.34668) < 1e-4
    assert abs(bounds(0.18)["outer_size"] - 1.2195) < 1e-3
    assert abs(bounds(R_FILL)["dimension"] - 3) < 1e-9

def test_distinct_points_three_levels():
    st, _ = build_tour(0)
    for r in (0.15, R_SEPARATE, 0.347):
        pts = {tuple(round(c, 9) for c in address_to_point(d, r, st)) for d in itertools.product(range(24), repeat=3)}
        assert len(pts) == 13824


def test_overlap_known_values():
    for r in KNOWN_COLLIDING:
        assert overlap_check(r)["collides"]
    for r in (1 / 5, 1 / 7, 0.14, 0.2, 2 / 5):
        assert not overlap_check(r)["collides"]
    assert overlap_check(0.14)["guaranteed_all_depths"] and overlap_check(0.2)["guaranteed_all_depths"]
    assert not overlap_check(0.21)["guaranteed_all_depths"]

def test_capacity():
    c = capacity(1 / 7, 5)
    assert c["addresses"] == 7962624 and abs(c["bits"] - 22.925) < 1e-3
    assert abs(c["inner_spacing"] - D_MIN / 7 ** 4) < 1e-15

def test_turn_order_per_level_matters():
    """Same address, different turn order at level 2 -> different point. The choice is an open question."""
    a, _ = build_tour(0); b, _ = build_tour(1)
    d = next(d for d in range(24) if bend_point(a[d]) != bend_point(b[d]))
    assert address_to_point([0, d], 0.14, a) != address_to_point([0, d], 0.14, [a, b])


def test_guarantee_one_fifth_proof():
    """Every nonzero first difference d1 has a linear map f with |f(d1)| >= max|f| / 4,
    so no collision is possible for r <= 1/5 at any finite depth (exact fractions)."""
    import itertools
    from fractions import Fraction
    from bformation.geometry import bend_point, positions
    from bformation.address import R_GUARANTEE
    P = [bend_point(s) for s in positions()]
    D = {tuple(int(round((a - b) * 2)) for a, b in zip(p, q)) for p in P for q in P}
    fs = [f for f in itertools.product(range(-2, 3), repeat=3) if any(f)]
    dot = lambda f, d: sum(a * b for a, b in zip(f, d))
    maxf = {f: max(abs(dot(f, d)) for d in D) for f in fs}
    worst = min(max(Fraction(abs(dot(f, d1)), maxf[f]) for f in fs) for d1 in D if any(d1))
    assert worst == Fraction(1, 4) and R_GUARANTEE == 1 / 5
