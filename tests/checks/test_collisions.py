import sys
from fractions import Fraction
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "checks" / "scripts"))
from search import colliding, merge_close, DIFFS, NONZERO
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
