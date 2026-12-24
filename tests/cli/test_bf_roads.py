"""bf road and bf shortcut."""
from pathlib import Path
from bfcli.cli import run

EX = Path(__file__).resolve().parents[2] / "examples" / "shortcut1.json"


def test_road_inside_window():
    code, lines = run(["road", "1/5"])
    text = "\n".join(lines)
    assert code == 0 and "inside the window" in text
    assert "crosspoint X 2/3 · inner world's entrance 3/4 · dot 1" in text and "X lies 1/12" in text


def test_road_at_one_quarter_and_above():
    code, lines = run(["road", "1/4"])
    assert code == 1 and any("X is the entrance" in l for l in lines)
    code, lines = run(["road", "0.3"])
    assert code == 1 and any("X is inside the world's reach" in l for l in lines)


def test_shortcut1_example():
    code, lines = run(["shortcut", str(EX), "--r", "1/5"])
    text = "\n".join(lines)
    assert code == 0
    assert "X    (1/3, 1)  2/3 of the way along Bo-U, 1/3 along L-T · on its road at 2/3" in text
    assert "TUXM   area 1/3" in text and "TUX    area 1/6" in text
    assert "1,104 pairs: cross inside both 0 · meet at the center 276 · meet at an end 48 · pass by 720" in text
    assert "X    outside every world's reach · on its own road at 2/3, before the entrance (3/4)" in text


def test_shortcut_bad_file():
    code, lines = run(["shortcut", "no_such_drawing.json"])
    assert code == 2 and lines[0].startswith("error")
