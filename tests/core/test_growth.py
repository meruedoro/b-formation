"""Growth path under the emerged settings, read back from its picture alone (bformation/growth.py)."""
import pytest
import bformation.growth as gr
from bformation.growth import growth_path, read_growth, tour_from, address_index
from bformation.geometry import START, turn, positions


def test_tour_from_starts_anywhere_and_keeps_the_rule():
    for start in positions()[:6]:
        t = tour_from(3, start)
        s, seen = start, {start}
        for a in t:
            s = turn(s, *a); seen.add(s)
        assert len(t) == 23 and len(seen) == 24
        assert all(t[i][0] != t[i + 1][0] for i in range(22))


def test_emerged_depth2_reads_clean():
    for seed in (0, 1000, 2000):
        for order in ("same", "own"):
            res = read_growth(growth_path(2, 0.2, seed=seed, order=order))
            assert res == {"dots": 576, "steps": 575, "forks": 0, "hidden": 0, "clean": True}


def test_emerged_depth3_reads_clean():
    res = read_growth(growth_path(3, 0.19, seed=0))
    assert res["dots"] == 13824 and res["steps"] == 13823 and res["clean"]


def test_drawing_the_closing_step_forks_at_every_world():
    res = read_growth(growth_path(2, 0.2, seed=0, closing=True))
    assert res["steps"] == 600 and res["forks"] >= 24 and not res["clean"]


def test_first_formation_lap_first_does_not_read():
    res = read_growth(growth_path(2, 0.2, seed=0, order="own", time_order="lap_first"))
    assert res["steps"] == 598 and res["forks"] >= 20 and not res["clean"]


def _seeds_by_address(depth, order, seed=0):
    """Which base tour (seed) each world gets, keyed by the world's address prefix."""
    log, orig = [], gr.tour_from

    def spy(sd, start, closed=False):
        log.append(sd)
        return orig(sd, start, closed)
    gr.tour_from = spy
    try:
        growth_path(depth, 0.2, seed=seed, order=order)
    finally:
        gr.tour_from = orig
    keys = []

    def walk(prefix):
        keys.append(prefix)
        if len(prefix) + 1 < depth:
            for k in range(24):
                walk(prefix + (k,))
    walk(())
    assert len(keys) == len(log)
    return dict(zip(keys, log))


def test_address_index_is_permanent_and_one_to_one():
    assert [address_index(p) for p in ((), (0,), (23,), (0, 0), (23, 23))] == [0, 1, 24, 25, 600]
    worlds = [()] + [(a,) for a in range(24)] + [(a, b) for a in range(24) for b in range(24)]
    assert len({address_index(p) for p in worlds}) == 601


def test_address_order_reads_clean():
    for seed in (0, 1000, 2000):
        res = read_growth(growth_path(2, 0.2, seed=seed, order="address"))
        assert res == {"dots": 576, "steps": 575, "forks": 0, "hidden": 0, "clean": True}


def test_drawing_deeper_keeps_every_world_for_same_and_address_not_for_own():
    kept = {}
    for order in ("same", "address", "own"):
        s2, s3 = _seeds_by_address(2, order), _seeds_by_address(3, order)
        assert len(s2) == 25 and len(s3) == 601
        kept[order] = sum(s3[p] == s2[p] for p in s2)
    assert kept == {"same": 25, "address": 25, "own": 2}
    s3 = _seeds_by_address(3, "address")
    assert len(set(s3.values())) == 601                      # every world its own tour
    assert all(s3[p] == address_index(p) for p in s3)        # seed 0: the tour number is the address number


def test_address_order_same_picture_at_every_depth():
    """The first world's 24 shots, drawn at depth 2 and at depth 3, visit the same 24 positions in the same order."""
    g2, g3 = growth_path(2, 0.2, seed=0, order="address"), growth_path(3, 0.2, seed=0, order="address")
    w2 = [g2.info[d][1] for d in g2.dots[:24]]
    w3 = [g3.info[d][1] for d in g3.dots[:24 * 24:24]]
    assert w2 == w3 and len(set(w2)) == 24


def test_unknown_order_is_refused():
    with pytest.raises(ValueError):
        growth_path(2, 0.2, order="other")
