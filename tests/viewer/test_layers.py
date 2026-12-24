"""Growth path, roads and the day, all exported from the core."""
import sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "viewer"))
import build_viewer as bv
from bformation.growth import growth_path, read_growth
from bformation.roads import road_layout
from bformation.day import clock_text

OUT, DATA = bv.build(Path(__file__).resolve().parents[2] / "build" / "test_build.html")


def test_growth_paths_come_from_core_and_read_clean():
    g = DATA["growth"]
    assert g["ratios"] == [0.14, 0.19, 0.2] and len(g["paths"]) == 6
    for key, p in g["paths"].items():
        assert len(p["dots"]) == 576 and len(p["steps"]) == 575
        assert p["read"] == {"dots": 576, "steps": 575, "forks": 0, "hidden": 0, "clean": True}
    core = growth_path(2, 0.19, seed=0, order="own")
    assert DATA["growth"]["paths"]["0.19|own"]["dots"][100] == [round(c, 6) for c in core.dots[100]]


def test_first_formation_steps_every_24_dots():
    steps = DATA["growth"]["paths"]["0.2|same"]["steps"]
    assert [i for i, s in enumerate(steps) if s[5] == 0] == [24 * k + 23 for k in range(23)]


def test_times_are_shot_numbers_read_as_time():
    t = DATA["growth"]["times"]
    assert t[0] == "00:00:00" and t[257] == "10:42:30" and t[575] == "23:57:30"
    assert t[24 * 12] == clock_text([12]) == "12:00:00"


def test_roads_match_core_layout():
    by = {e["r"]: e for e in DATA["roads"]["layout"]}
    assert DATA["roads"]["crosspoint"] == 2 / 3
    assert by[0.2]["entrance_text"] == "3/4" and by[0.2]["gap_text"] == "1/12" and by[0.2]["in_window"]
    assert by[0.25]["x_is_entrance"] and not by[0.14]["looks_touching"]
    assert abs(by[0.19]["entrance"] - float(road_layout(0.19)["entrance"])) < 1e-12


def test_day_rhythms():
    d = DATA["day"]
    assert [r["p"] for r in d["rhythms"]] == [8, 12]
    assert [r["count"] for r in d["rhythms"]] == [864, 27456]
    for r in d["rhythms"]:
        assert len(r["turns"]) == 24 and r["turns"][:r["p"]] * (24 // r["p"]) == r["turns"]
        assert len({tuple(p) for p in r["bend_points"]}) == 24
    assert d["orders"] == {"1": 1, "2": 9, "3": 8, "4": 6}


def test_page_holds_layers_and_stays_small():
    html = OUT.read_text(encoding="utf-8")
    assert '"growth":' in html and '"roads":' in html and '"day":' in html
    assert OUT.stat().st_size < 1024 * 1024
