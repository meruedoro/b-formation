"""Geometry of the B-formation: blades, quarter turns, bend points."""
import math

AXES = 3
TURNS = [(0, 1), (0, -1), (1, 1), (1, -1), (2, 1), (2, -1)]   # (axis, sign): quarter turn around x/y/z
START = ((0, 1, 0), (1, 0, 0))                                 # (spine d, bulge b)
R_CORE = math.sqrt(2.5)                                       # distance of every bend point from center
D_MIN = math.sqrt(0.5)                                        # closest pair of the 24 bend points
R_SEPARATE = D_MIN / (2 * R_CORE + D_MIN)                     # ~0.1827: copies never overlap below this
R_FILL = 24 ** (-1 / 3)                                       # ~0.3467: dimension reaches 3


def _rot(v, axis, sign):
    x, y, z = v
    if axis == 0: return (x, -sign * z, sign * y)
    if axis == 1: return (sign * z, y, -sign * x)
    return (-sign * y, sign * x, z)


def turn(state, axis, sign):
    """Quarter turn of a blade (spine, bulge) around one axis."""
    return (_rot(state[0], axis, sign), _rot(state[1], axis, sign))


def positions():
    """All 24 blades reachable from START by quarter turns (breadth-first)."""
    seen, frontier = {START}, [START]
    while frontier:
        s = frontier.pop()
        for a, g in TURNS:
            n = turn(s, a, g)
            if n not in seen:
                seen.add(n); frontier.append(n)
    return sorted(seen)


def bend_point(state):
    """Outer point of the upper bend: 1.5*spine + 0.5*bulge. One distinct point per blade."""
    d, b = state
    return tuple(1.5 * d[i] + 0.5 * b[i] for i in range(3))


def _rot_angle(v, axis, t):
    x, y, z = v; c, s = math.cos(t), math.sin(t)
    if axis == 0: return (x, y * c - z * s, y * s + z * c)
    if axis == 1: return (x * c + z * s, y, -x * s + z * c)
    return (x * c - y * s, x * s + y * c, z)
