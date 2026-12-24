import math

from bformation.geometry import positions, bend_point, turn, START, TURNS, R_CORE


def test_positions():
    P = positions()
    assert len(P) == 24
    pts = {bend_point(s) for s in P}
    assert len(pts) == 24
    assert all(abs(math.sqrt(sum(c * c for c in p)) - R_CORE) < 1e-12 for p in pts)

def test_2d_reach():
    seen, fr = {START}, [START]
    while fr:
        s = fr.pop(); n = turn(s, 2, 1)
        if n not in seen: seen.add(n); fr.append(n)
    assert len(seen) == 4

def test_fixed_turn_order_4():
    for t in TURNS:
        s, k = turn(START, *t), 1
        while s != START: s, k = turn(s, *t), k + 1
        assert k == 4
