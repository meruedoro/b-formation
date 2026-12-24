"""Inside the window 0.1827 < r < 1/5 only ring neighbours come close; their gap is exact."""
import math
import sys
from fractions import Fraction as F
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "checks" / "scripts"))
import window as w  # noqa: E402


def test_ring_gap_formula_exact():
    ok, n = w.check_ring_formula()
    assert ok and n == 48


def test_other_pairs_farther_and_next_pairs_exact():
    ok, n = w.check_opposite_formula()
    assert ok and n == 24
    lb, dmin = w.nonring_lower_bound(F(1, 5))
    edge = 1 / (1 + 2 * math.sqrt(5))
    assert dmin == 1 and lb > (1 - 5 * edge) / (math.sqrt(2) * (1 - edge))


def test_search_matches_formulas_and_edge():
    a, b = (F(-3, 2), F(-1, 2), F(0)), (F(-3, 2), F(0), F(-1, 2))          # a ring pair
    lo, up = w.bnb_distance(a, b, 0.19)
    g = (1 - 5 * 0.19) / (math.sqrt(2) * (1 - 0.19))
    assert lo <= g + 1e-9 and abs(up - g) < 1e-6
    edge = 1 / (1 + 2 * math.sqrt(5))
    assert abs(edge - math.sqrt(0.5) / (2 * math.sqrt(2.5) + math.sqrt(0.5))) < 1e-15
