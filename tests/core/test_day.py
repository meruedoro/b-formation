"""The 24 positions as the 24 hours of a day (bformation/day.py)."""
from fractions import Fraction as F
from bformation.day import (time_of_address, clock_text, address_of_time, has_finite_address,
                            rotation_orders, rhythm_tours)


def test_address_is_time_of_day():
    assert time_of_address([12]) == (12, 0, 0)
    assert time_of_address([10, 12]) == (10, 30, 0)
    assert clock_text([6, 6]) == "06:15:00" and clock_text([0, 1]) == "00:02:30"
    assert address_of_time(10, 30) == ([10, 12], True)
    digits, finite = address_of_time(10, 1)
    assert not finite and digits[:4] == [10, 0, 9, 14]


def test_only_every_fifth_minute_has_a_finite_address():
    finite = [m for m in range(1440) if has_finite_address(m // 60, m % 60)]
    assert len(finite) == 288 and all(m % 5 == 0 for m in finite)


def test_no_fixed_hour_step():
    assert rotation_orders() == {1: 1, 2: 9, 3: 8, 4: 6}


def test_rhythms():
    for p in (1, 2, 3, 4, 6):
        assert rhythm_tours(p) == []
    assert len(rhythm_tours(8)) == 864
    assert len(rhythm_tours(12, limit=5)) == 5
