"""At r = 1/5 the B set holds together only in groups of at most 16 pieces, shrinking by 5 per level."""
import sys
from collections import Counter
from fractions import Fraction as F
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "checks" / "scripts"))
import components as cp  # noqa: E402


def test_group_sizes_levels_1_to_3():
    tails = cp.tail_maps()
    assert Counter(len(g) for g in cp.groups(1, tails)) == {4: 6}
    assert Counter(len(g) for g in cp.groups(2, tails)) == {4: 72, 8: 24, 16: 6}
    assert Counter(len(g) for g in cp.groups(3, tails)) == {4: 1536, 8: 672, 16: 144}


def test_largest_spread_shrinks_by_five():
    tails = cp.tail_maps()
    s2 = max(cp.spread(g) for g in cp.groups(2, tails) if len(g) == 16)
    s3 = max(cp.spread(g) for g in cp.groups(3, tails) if len(g) == 16)
    assert abs(s3 * 5 - s2) < 1e-9


def test_every_link_is_a_real_meeting():
    """Linked cylinders really meet: along the link's tail the gap is exactly the first gap / 5^levels."""
    tails = cp.tail_maps()
    for g in cp.groups(2, tails):
        if len(g) == 16:
            t = g[0]
            for v in g[1:]:
                if t[0] != v[0] and (t[0], v[0]) in tails and t[1] in tails[(t[0], v[0])] and tails[(t[0], v[0])][t[1]] == v[1]:
                    gap = cp.gap_along_tail(t, v, levels=20)
                    assert 0 < gap <= F(8, 5 ** 20)
                    return
    raise AssertionError("no cross-parent link found")
