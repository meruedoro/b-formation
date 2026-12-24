import json, sys
from pathlib import Path
import pytest
sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from bfcli.cli import run
from bfcli import trails
from bformation import build_tour


def text(argv):
    code, lines = run(argv)
    return code, "\n".join(lines)


def test_ratio_known_numbers():
    code, out = text(["ratio", "1/3"])
    assert code == 1 and "468 / 576" in out and "8,676 / 13,824" in out
    code, out = text(["ratio", "0.25"])
    assert code == 1 and "11,328 / 13,824" in out
    code, out = text(["ratio", "0.2"])
    assert code == 0 and "proven" in out and "13,824 / 13,824" in out
    code, out = text(["ratio", "0.21", "--depth", "2"])
    assert code == 0 and "not covered" in out


def test_ratio_rejects_values_outside_0_1():
    with pytest.raises(SystemExit):
        run(["ratio", "1.2"])


def test_address_first_difference():
    assert "first at level 1 · step gap 1" in text(["address", "7.1", "6.1"])[1]
    assert "first at level 2 · step gap 1" in text(["address", "7.1", "7.2"])[1]
    assert "7.234e-05" in text(["address", "23.23.23"])[1]          # 25 - value = 24**-3
    with pytest.raises(SystemExit):
        run(["address", "7.24"])                                   # digits stop at 23


def test_tour_and_rules(tmp_path):
    good, bad = str(tmp_path / "good.json"), str(tmp_path / "bad.json")
    assert run(["tour", "--seed", "0", "-o", good])[0] == 0
    code, out = text(["rules", good])
    assert code == 0 and "rule         kept" in out and "closes on the start: yes" in out
    run(["tour", "--seed", "4", "--no-rule", "--open", "-o", bad])
    code, out = text(["rules", bad])
    assert code == 1 and "broken at turn(s)" in out


def test_picture_records_no_order(tmp_path):
    tour, pic = str(tmp_path / "t.json"), str(tmp_path / "p.json")
    run(["tour", "--seed", "1", "-o", tour])
    run(["picture", tour, "--shots", "24", "-o", pic])
    data = json.loads(Path(pic).read_text())
    assert data["dots"] == sorted(data["dots"]) and len(data["dots"]) == 24 and len(data["arcs"]) == 23


def test_read_with_rule_is_exact(tmp_path):
    for seed in range(5):
        tour = str(tmp_path / f"t{seed}.json")
        run(["tour", "--seed", str(seed), "-o", tour])
        for k in (1, 6, 12, 18, 24):
            pic = str(tmp_path / f"p{seed}_{k}.json")
            run(["picture", tour, "--shots", str(k), "-o", pic])
            code, out = text(["read", pic])
            assert code == 0 and f"read         {k} steps" in out


def test_read_without_rule_can_fail(tmp_path):
    failures = 0
    for seed in range(10):
        tour, pic = str(tmp_path / f"t{seed}.json"), str(tmp_path / f"p{seed}.json")
        run(["tour", "--seed", str(seed), "--no-rule", "--open", "-o", tour])
        run(["picture", tour, "--shots", "24", "-o", pic])
        failures += run(["read", pic])[0] == 1
    assert failures >= 1


def test_collisions_over_60_tours():
    rows = [trails.collisions(*build_tour(seed), True) for seed in range(60)]
    crossings = sum(r["crossings"] for r in rows) / 60
    retraces = sum(r["retraces"] for r in rows) / 60
    no_retrace = sum(r["retraces"] == 0 for r in rows)
    assert 16 < crossings < 18 and 2.3 < retraces < 3.1 and 3 <= no_retrace <= 7     # measured: 16.8 · 2.7 · 5
    assert all(2 <= r["first_crossing_step"] <= 12 for r in rows)                     # measured: steps 2-10
    assert all(r["formation_collision_step"] == 25 for r in rows)


def test_corners_stay_emptiest():
    for seed in range(6):
        states, turns = build_tour(seed)
        for depth, r in ((1, 0.25), (2, 0.25)):
            g = trails.gaps(states, turns, r, depth)
            m = {k: sum(v) / len(v) for k, v in g.items()}
            assert m["corners"] > m["edges"] > m["axes"]
