import json, sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "viewer"))
import build_viewer as bv
from bformation import check_rule, address_to_point, build_tour

OUT, DATA = bv.build(Path(__file__).resolve().parents[2] / "build" / "test_build.html")
BY_LABEL = {e["label"]: e for e in DATA["ratios"]}


def test_page_holds_data():
    html = OUT.read_text(encoding="utf-8")
    assert bv.PLACEHOLDER not in html and '"tours":' in html
    assert OUT.stat().st_size < 3 * 1024 * 1024


def test_tours_come_from_core_and_obey_rule():
    assert [t["seed"] for t in DATA["tours"]] == list(bv.SEEDS)
    for t in DATA["tours"]:
        assert len(t["states"]) == 24 and len(t["turns"]) == 24 and len(t["bend_points"]) == 24
        assert check_rule([tuple(x) for x in t["turns"]]) == []


def test_ratio_status_known_numbers():
    assert len(DATA["ratios"]) == 47
    assert BY_LABEL["0.25"]["collides"] and BY_LABEL["0.25"]["distinct"] == 11328
    assert BY_LABEL["1/3"]["collides"] and BY_LABEL["1/3"]["distinct"] == 8676
    assert BY_LABEL["0.14"]["guaranteed"] and not BY_LABEL["0.14"]["collides"]
    assert BY_LABEL["0.2"]["guaranteed"] and not BY_LABEL["0.2"]["collides"]
    assert not BY_LABEL["0.205"]["guaranteed"]


def test_check_points_equal_core():
    same = build_tour(0)[0]
    own = [build_tour(s)[0] for s in bv.SEEDS]
    assert len(DATA["checks"]) == 8
    for c in DATA["checks"]:
        expect = address_to_point(c["address"], c["r"], same if c["mode"] == "same" else own)
        assert c["point"] == list(expect)


def test_turn_order_choice_is_visible():
    pts = {c["mode"]: c["point"] for c in DATA["checks"] if c["address"] == [5, 17, 3]}
    assert pts["same"] != pts["own"]


def test_turn_order_moves_addresses_not_the_point_set():
    """Each level still visits all 24 positions, so the set of points seen from afar is the same."""
    import itertools
    same = build_tour(0)[0]
    own = [build_tour(s)[0] for s in bv.SEEDS]
    key = lambda p: tuple(round(c, 9) for c in p)
    addrs = list(itertools.product(range(24), repeat=3))
    a = {key(address_to_point(d, 0.2, same)) for d in addrs}
    b = {key(address_to_point(d, 0.2, own)) for d in addrs}
    assert a == b and len(a) == 13824
