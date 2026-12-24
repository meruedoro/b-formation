"""Roads from the center to the dots and the Shortcut 1 drawing (bformation/roads.py), exact fractions."""
from fractions import Fraction as F
from bformation.roads import (BASE, road_layout, road_addresses, entrance_fraction, opposite, evaluate, to3d)
from bformation.geometry import positions, bend_point

SHORTCUT1 = {"points": {"X": {"cross": [["Bo", "U"], ["L", "T"]]}},
             "lines": [["Bo", "U"], ["L", "T"]], "shapes": [["T", "U", "X", "M"], ["T", "U", "X"], ["X", "U", "L"]]}


def test_u_is_the_dot_and_x_is_two_thirds_of_it():
    for s in positions():
        u = to3d(BASE["U"], s)
        assert tuple(float(c) for c in u) == bend_point(s)
        assert to3d((F(1, 3), F(1)), s) == tuple(F(2, 3) * c for c in u)
        assert opposite(s) in positions()


def test_entrance_and_window():
    assert entrance_fraction(F(1, 5)) == F(3, 4) and entrance_fraction(F(1, 4)) == F(2, 3)
    lay = road_layout(F(1, 5))
    assert lay["in_window"] and lay["gap"] == F(1, 12) and not lay["x_is_entrance"]
    assert road_layout(F(1, 4))["x_is_entrance"] and not road_layout(0.14)["looks_touching"]


def test_points_on_the_road_converge_to_the_entrance():
    pts = road_addresses(F(1, 5), 5)
    assert len(pts) == 8 and pts[0] == ("----", F(469, 625))
    assert all(F(3, 4) < f <= 1 for _, f in pts)


def test_shortcut1_reproduced():
    e = evaluate(SHORTCUT1, F(1, 5))
    assert e["points"]["X"]["local"] == (F(1, 3), F(1))
    assert e["lines_in_one_B"][0][2] == "cross inside both at (1/3, 1)"
    assert [(n, a) for n, a, _ in e["shapes"]] == [("TUXM", F(1, 3)), ("TUX", F(1, 6)), ("XUL", F(1, 12))]
    assert e["across_positions"]["kinds"] == {"meet at the center": 276, "pass by": 720,
                                              "parallel apart": 60, "meet at an end": 48}
    assert e["worlds"]["points"]["X"] == {"within_reach_of": 0,
                                          "road": "on its own road at 2/3, before the entrance (3/4)"}
