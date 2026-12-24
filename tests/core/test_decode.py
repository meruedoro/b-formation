"""decode.py: the mod-5 decoder at r = 1/5 and the meeting of infinite addresses."""
import itertools
import random
from fractions import Fraction as F
import pytest
from bformation.decode import (MEETING_EXAMPLE, POINTS, decode, depth_gap, limit_point, limits_separated,
                               meeting_pairs, point_of, snap, tail_bound)


def test_decoder_exhaustive_to_depth_3():
    for k in (1, 2, 3):
        for addr in itertools.product(range(24), repeat=k):
            assert decode(point_of(addr), k) == list(addr)


def test_decoder_sample_depth_6():
    rng = random.Random(8)
    for _ in range(2000):
        addr = [rng.randrange(24) for _ in range(6)]
        assert decode(point_of(addr), 6) == addr


def test_decoder_rejects_other_points():
    with pytest.raises(ValueError):
        decode((F(1, 3), 0, 0), 2)
    with pytest.raises(ValueError):
        decode(point_of([3, 5]), 3)


def test_meeting_at_one_fifth():
    e = MEETING_EXAMPLE
    assert limit_point([e["A"]], e["C"]) == limit_point([e["B"]], e["D"]) == e["meet"]
    gaps = [depth_gap(k) for k in (1, 2, 3, 10)]
    assert all(g > 0 for g in gaps)
    for k, g in zip((1, 2, 3, 10), gaps):
        assert abs(g - 0.5 ** 0.5 / 5 ** (k - 1)) < 1e-15
    assert meeting_pairs() == 96


def test_no_meeting_below_one_fifth():
    assert tail_bound(F(1, 5)) == 1 and not limits_separated(F(1, 5))
    assert limits_separated(F(1, 6)) and limits_separated(F(199, 1000))
    assert meeting_pairs(F(1, 6)) == 0


def test_snap_from_decimals():
    p = point_of([7, 15, 3])
    rounded = tuple(round(float(x), 6) for x in p)
    s, err = snap(rounded, 3)
    assert s == p and err < 1e-6 and decode(s, 3) == [7, 15, 3]
