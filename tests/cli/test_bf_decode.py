"""bf decode and bf meet."""
from bfcli.cli import run


def test_decode_round_trip_through_address():
    code, lines = run(["address", "7.15.3", "--r", "1/5"])
    point = lines[1].split("point")[1].split("(r =")[0].strip()
    code, lines = run(["decode", point, "--depth", "3", "--seed", "0"])
    text = "\n".join(lines)
    assert code == 0 and "witness      rebuilt point equals the input" in text
    assert "address      24.7.15.3  (shot numbers in tour seed 0" in text


def test_decode_meeting_point_and_bad_point():
    code, lines = run(["decode", "(-1/8, 1/8, -3/2)", "--depth", "2"])
    assert code == 1 and lines[0].startswith("no address")
    code, lines = run(["decode", "(0.3, 0, 0)", "--depth", "2"])
    assert code == 1 and lines[0].startswith("no address")


def test_meet():
    code, lines = run(["meet", "1/5"])
    text = "\n".join(lines)
    assert code == 1 and "both converge to (-1/8, 1/8, -3/2)" in text
    assert "1: 0.707107 · 2: 0.141421 · 3: 0.028284" in text and "96 ordered pairs" in text
    code, lines = run(["meet", "0.19"])
    assert code == 0 and "separated" in lines[-1]
