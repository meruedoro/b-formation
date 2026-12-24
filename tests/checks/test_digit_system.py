"""At r = 1/5 each world touches exactly two siblings (same spine, quarter-turned bulge), 6 rings of 4."""
import sys
from fractions import Fraction as F
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "checks" / "scripts"))
import digit_system as ds  # noqa: E402


def test_offsets_are_twelve_self_loops_without_zero():
    keep, edges, pairs, adj, rings = ds.graph()
    assert len(keep) == 12 and (0, 0, 0) not in keep
    assert all(sorted(abs(x) for x in T) == [0, 5, 5] for T in keep)
    assert all(len(e) == 1 and e[0][1] == T and e[0][2] == 2 for T, e in edges.items())


def test_six_rings_of_four_by_face_and_spine():
    keep, edges, pairs, adj, rings = ds.graph()
    assert len(pairs) == 48 and all(len(v) == 2 for v in adj.values())
    assert sorted(len(r) for r in rings) == [4] * 6
    for ring in rings:                      # all four bend points on one face: one coordinate is the same +-3
        assert any(len({p[i] for p in ring}) == 1 and abs(ring[0][i]) == 3 for i in range(3))


def test_contact_points_meet_in_the_limit_exactly():
    """Two ring neighbours, any mix of the two tail digit pairs: the gap shrinks by 5 per level (exact fractions)."""
    keep, edges, pairs, adj, rings = ds.graph()
    a, b = pairs[0]
    T = tuple(5 * x for x in ds.sub(b, a))
    d0 = edges[T][0][0]
    tails = [(u, v) for u in ds.POINTS for v in ds.POINTS if ds.sub(u, v) == d0]
    assert len(tails) == 2
    for pattern in ([0] * 12, [1] * 12, [0, 1] * 6, [1, 1, 0] * 4):
        gap = [F(a[i] - b[i]) + sum(F(1, 5 ** (k + 1)) * (tails[c][0][i] - tails[c][1][i]) for k, c in enumerate(pattern))
               for i in range(3)]
        assert max(abs(g) for g in gap) == F(max(abs(x) for x in ds.sub(a, b)), 5 ** 12)
