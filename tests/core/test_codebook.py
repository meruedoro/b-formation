"""codebook.py: the 24 dots as a self-checking codebook at r = 1/5."""
import itertools
import random
from fractions import Fraction as F
from bformation.codebook import encode, error, greedy_margin, rebuild, verify
from bformation.decode import point_of


def test_every_code_checks_itself_to_depth_3():
    for k in (1, 2, 3):
        for code in itertools.product(range(24), repeat=k):
            v = verify(list(code))
            assert v["decoder"] and v["re_encode"]


def test_deep_codes_sample():
    rng = random.Random(9)
    for _ in range(300):
        code = [rng.randrange(24) for _ in range(8)]
        assert verify(code) == {"point": point_of(code), "decoder": True, "re_encode": True}


def test_margin_is_exactly_one():
    assert greedy_margin() == 1


def test_encode_any_point_and_error_shrinks():
    rng = random.Random(4)
    for _ in range(50):
        x = [F(rng.randint(-150, 150), 100) for _ in range(3)]
        errs = [error(x, encode(x, k)) for k in (1, 3, 6)]
        assert errs[2] <= errs[1] <= errs[0] + 1e-12


def test_rebuild_is_exact():
    assert rebuild([12, 20, 18]) == (F(-1, 5), F(-1, 25), F(38, 25))
    assert encode((F(-1, 5), F(-1, 25), F(38, 25)), 3) == [12, 20, 18]
