"""bf encode and bf verify."""
from bfcli.cli import run


def test_encode_exact_point_round_trip():
    code, lines = run(["encode", "(-1/5, -1/25, 38/25)", "--depth", "3", "--seed", "0"])
    text = "\n".join(lines)
    assert code == 0 and "code         positions 12.20.18" in text and "address      24.7.15.3" in text
    assert "error        0.000000" in text and "gives the code back: yes" in text


def test_encode_any_point():
    code, lines = run(["encode", "(0.3, -1.2, 0.8)", "--depth", "4"])
    text = "\n".join(lines)
    assert code == 0 and "decoder gives the code back: yes" in text and "error        " in text


def test_verify_positions_and_shots():
    code, lines = run(["verify", "12.20.18"])
    assert code == 0 and lines[1] == "point        (-1/5, -1/25, 38/25)"
    code, lines = run(["verify", "7.15.3", "--seed", "0"])
    assert code == 0 and "code         positions 12.20.18  (outermost first)" in lines[0]
