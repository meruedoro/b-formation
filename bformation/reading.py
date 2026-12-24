"""Reverse read of a long-exposure picture."""
import math

from .geometry import TURNS, START, bend_point, _rot_angle


def _on_arc(q, P, axis, sign, tol=1e-6):
    """Is point q on the quarter arc that starts at P and turns (axis, sign)?
    NOTE: the plane uses cyclic order (axis+1, axis+2). Using sorted order flips the y-axis direction
    and gives wrong counts."""
    i, j = (axis + 1) % 3, (axis + 2) % 3
    if abs(q[axis] - P[axis]) > tol: return False
    r1, r2 = math.hypot(P[i], P[j]), math.hypot(q[i], q[j])
    if abs(r1 - r2) > tol or r1 < tol: return False
    d = ((math.atan2(q[j], q[i]) - math.atan2(P[j], P[i])) * sign) % (2 * math.pi)
    return d <= math.pi / 2 + tol or d > 2 * math.pi - tol


def reverse_read(drawn_arcs, dots):
    """Read the step count from a long-exposure picture.
    drawn_arcs: list of (start_point, (axis, sign)) — unordered, unlabeled.
    dots: set of bend points (one per shot), unordered. Start = bend_point(START), known to the reader.
    Meant for pictures made by picture(): it does not check that every drawn arc belongs to a valid tour.
    Returns (count, fork_point_or_None)."""
    key = lambda p: tuple(round(c, 6) for c in p)
    dotmap = {key(p): p for p in dots}
    on = lambda q: any(_on_arc(q, P, a, s) for P, (a, s) in drawn_arcs)
    adj = {}
    for P in dots:
        for a, s in TURNS:
            Q = key(_rot_angle(P, a, s * math.pi / 2))
            if Q not in dotmap: continue
            if all(on(_rot_angle(P, a, s * j / 24 * math.pi / 2)) for j in range(25)):
                adj.setdefault(key(P), set()).add(Q); adj.setdefault(Q, set()).add(key(P))
    path = [key(bend_point(START))]; used = set(path)
    while True:
        nxt = [n for n in adj.get(path[-1], ()) if n not in used]
        if len(nxt) != 1:
            return len(path), (dotmap[path[-1]] if len(nxt) > 1 else None)
        path.append(nxt[0]); used.add(nxt[0])


def picture(states, turns, k):
    """The long-exposure picture after k shots: arcs between consecutive shots + dots."""
    arcs = [(bend_point(states[i]), turns[i]) for i in range(k - 1)]
    return arcs, {bend_point(states[i]) for i in range(k)}
