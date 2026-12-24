"""The shape certificate closes (60 shapes, none larger than 16) and predicts the direct counts."""
import sys
from collections import Counter
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "checks" / "scripts"))
import dust_certificate as dc  # noqa: E402
import components as cp  # noqa: E402

SHAPES, TRANS = dc.closure()


def test_closure_has_60_shapes_none_larger_than_16():
    sizes = Counter(sh.n for sh in SHAPES[1:])
    assert len(SHAPES) - 1 == 60 and sizes == {4: 6, 8: 48, 16: 6}


def test_prediction_equals_independent_union_find_levels_1_to_3():
    pred = dc.predict(SHAPES, TRANS, 3)
    tails = cp.tail_maps()
    for k in (1, 2, 3):
        assert pred[k] == dict(sorted(Counter(len(g) for g in cp.groups(k, tails)).items()))


def test_prediction_levels_4_5_and_piece_totals():
    pred = dc.predict(SHAPES, TRANS, 6)
    assert pred[4] == dc.DIRECT[4] and pred[5] == dc.DIRECT[5]
    assert all(sum(s * n for s, n in pred[k].items()) == 24 ** k for k in pred)
