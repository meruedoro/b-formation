import sys
from fractions import Fraction
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "checks" / "scripts"))
from search import colliding, exact_root, merge_close, DIFFS, NONZERO
from bound import guarantee


def test_difference_set():
    assert len(DIFFS) == 253 and len(NONZERO) == 252


def test_depth2_list():
    assert [round(r, 6) for r, _ in colliding(2, 0.10, 0.76)] == [0.25, 0.333333, 0.5, 0.666667, 0.75]


def test_depth3_count_and_smallest():
    found = colliding(3, 0.10, 0.7501)
    assert len(found) == 41 and abs(found[0][0] - 0.207107) < 1e-6


def test_depth4_below_depth3():
    assert [round(r, 6) for r, _ in colliding(4, 1 / 7, 0.2071)] == [0.201314, 0.202678, 0.204095, 0.205569]


def test_nothing_between_one_seventh_and_one_fifth():
    for k in (2, 3, 4):
        assert colliding(k, 1 / 7, 0.2) == []


def test_one_fifth_guarantee():
    m, d1, f, limit = guarantee()
    assert m == Fraction(1, 4) and limit == Fraction(1, 5) and d1 == (-1, -1, 0)


def test_near_equal_roots_count_once():
    """A repeated root returned as several nearly equal numbers must count once (the Mac's numpy did this at 0.5)."""
    assert merge_close([0.4999999999, 0.5, 0.5000000001, 0.25]) == [0.25, 0.5]
    assert len(merge_close([0.2002, 0.2003])) == 2


def test_a_root_at_the_excluded_end_is_no_hit():
    """Rounding puts the double root 1/2 just inside (0.49999, 0.5); the exact root is the end itself."""
    assert colliding(4, .49999, .5) == []
    assert any(r == 0.5 for r, _ in colliding(3, .49999, .50001))


def test_near_miss_is_not_a_collision():
    assert exact_root([(-1, -1, 0), (4, 4, 0)], .2500000001) == Fraction(1, 4)
    assert exact_root([(-1, -1, 0), (4, 4, 0)], .26) is None


def test_facts_behind_the_short_proof():
    """checks/README.md, "Why the smallest colliding ratio is what it is"."""
    assert max(abs(c) for d in DIFFS for c in d) == 6
    small = [d for d in NONZERO if max(map(abs, d)) < 2]
    assert small and all(sum(c != 0 for c in d) == 2 for d in small)
    assert max(abs(d[i]) + abs(d[j]) for d in DIFFS for i, j in ((0, 1), (0, 2), (1, 2))) == 8
    assert (-1, -1, 0) in DIFFS and (4, 4, 0) in DIFFS
