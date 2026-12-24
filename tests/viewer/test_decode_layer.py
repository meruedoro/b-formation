"""The mod-5 decoder and the meeting limits at r = 1/5, exported from the core."""
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "viewer"))
import build_viewer as bv
from bformation import build_tour
from bformation import decode as dec

OUT, DATA = bv.build(Path(__file__).resolve().parents[2] / "build" / "test_build.html")


def test_decode_steps_come_from_core():
    d = DATA["decode"]
    states = build_tour(0)[0]
    assert d["shots"] == [7, 15, 3] and d["positions"] == [dec.POSITIONS.index(states[s]) for s in d["shots"]]
    assert d["rebuilt_equal"] and d["target_text"] == ["-1/5", "-1/25", "38/25"]
    assert [p["level"] for p in d["peel"]] == [3, 2, 1]
    for p in d["peel"]:
        doubled = [int(2 * c) % 5 for c in dec.POINTS[p["position"]]]
        assert p["remainders"] == doubled and len(p["world"]) == 24
        assert p["point"] in p["world"]


def test_meeting_paths_close_in_on_the_limit():
    m = DATA["decode"]["meet"]
    assert m["limit_text"] == ["-1/8", "1/8", "-3/2"] and m["pairs"] == 96 and m["tail_bound"] == 1
    gaps = m["gaps"]
    assert all(g > 0 for g in gaps) and all(abs(a / b - 5) < 1e-9 for a, b in zip(gaps, gaps[1:]))
    dist = lambda p: sum((x - y) ** 2 for x, y in zip(p, m["limit"])) ** 0.5
    assert dist(m["path_a"][-1]) < 1e-6 and dist(m["path_b"][-1]) < 1e-6


def test_page_holds_scene_7():
    html = OUT.read_text(encoding="utf-8")
    assert '"decode":' in html and 'data-s="6"' in html and "drawDecode" in html
    assert OUT.stat().st_size < 1024 * 1024
