"""Roads from the center to the dots, and points drawn inside one B. Exact fractions.

In a B's own frame (bulge, spine):
  Bo (0, 0)      the end of the straight line = the shared center of all 24 positions
  M  (0, 1)      middle of Bo and T          T (0, 2)    the other end of the straight line
  L  (1/2, 1/2)  middle of the lower bend    U (1/2, 3/2) middle of the upper bend = the dot of the shot
  X  (1/3, 1)    crosspoint of the shortcuts Bo-U and L-T
In 3D, for a position (spine d, bulge b): point = spine * d + bulge * b.

Road = the shortcut Bo-U, from the center to a dot. Along it (fraction of the way from the center):
  X at 2/3 · the inner world's entrance at (1 - 2r)/(1 - r) · the dot at 1.
The entrance is the limit of the address (U, -U, -U, ...): the dot, then its opposite dot forever.
X is the entrance exactly when r = 1/4 (the first colliding ratio, depth 2); for r <= 1/5 it lies before it."""
import itertools
from fractions import Fraction as F
from .geometry import positions, START, R_SEPARATE, R_CORE

BASE = {"Bo": (F(0), F(0)), "M": (F(0), F(1)), "T": (F(0), F(2)),
        "L": (F(1, 2), F(1, 2)), "U": (F(1, 2), F(3, 2))}
CROSS_FRACTION = F(2, 3)          # X lies 2/3 of the way from the center to the dot
R_X_ENTRANCE = F(1, 4)            # the ratio at which X is the inner world's entrance
R_NEVER_TOUCH = F(1, 5)           # up to here two addresses of equal length never share a point; at exactly 1/5 endless ones can
ZERO3 = (F(0), F(0), F(0))


def ratio(r):
    """A size ratio as an exact fraction (floats are read to 6 decimals)."""
    return r if isinstance(r, F) else F(r).limit_denominator(10 ** 6)


def to3d(local, state):
    """(bulge, spine) in a B's own frame -> 3D point for position state = (spine d, bulge b)."""
    d, b = state
    return tuple(local[1] * d[i] + local[0] * b[i] for i in range(3))


def opposite(state):
    """The position whose dot is the exact opposite of this one's: (-d, -b). It is one of the 24."""
    d, b = state
    o = (tuple(-c for c in d), tuple(-c for c in b))
    assert o in positions()
    return o


def entrance_fraction(r):
    """Where the road enters the inner world at the dot: (1 - 2r)/(1 - r) of the way from the center."""
    r = ratio(r)
    return (1 - 2 * r) / (1 - r)


def road_layout(r):
    r = ratio(r)
    e = entrance_fraction(r)
    return {"r": r, "crosspoint": CROSS_FRACTION, "entrance": e, "gap": e - CROSS_FRACTION,
            "looks_touching": float(r) > R_SEPARATE, "never_touch": r <= R_NEVER_TOUCH,
            "in_window": float(r) > R_SEPARATE and r <= R_NEVER_TOUCH, "x_is_entrance": r == R_X_ENTRANCE,
            "reach": float(r) / (1 - float(r)) * R_CORE}


def road_addresses(r, depth):
    """Addresses of depth `depth` that start at the dot and continue with the dot (+) or its opposite (-) only.
    These are the points of the growth on the line through the center and the dot. Returns (signs, fraction)
    for those on the road itself (fraction 0..1), nearest the center first."""
    r = ratio(r)
    out = []
    for signs in itertools.product((1, -1), repeat=depth - 1):
        f = 1 + sum(s * r ** (i + 1) for i, s in enumerate(signs))
        if 0 <= f <= 1:
            out.append(("".join("+" if s > 0 else "-" for s in signs), f))
    return sorted(out, key=lambda t: t[1])


# ---------- a drawing inside one B: named points, lines, shapes ----------
def _sub(p, q): return tuple(a - b for a, b in zip(p, q))
def _addv(p, q): return tuple(a + b for a, b in zip(p, q))
def _mulv(k, p): return tuple(k * a for a in p)
def _dot(p, q): return sum(a * b for a, b in zip(p, q))
def _cross(p, q): return (p[1] * q[2] - p[2] * q[1], p[2] * q[0] - p[0] * q[2], p[0] * q[1] - p[1] * q[0])


def _meet2(P1, P2, Q1, Q2):
    """Segments in the plane: (t, s) along each where they meet, 'parallel', or None."""
    u, w, d = _sub(P2, P1), _sub(Q2, Q1), _sub(Q1, P1)
    den = u[0] * w[1] - u[1] * w[0]
    if den == 0:
        return "parallel"
    t = (d[0] * w[1] - d[1] * w[0]) / den
    s = (d[0] * u[1] - d[1] * u[0]) / den
    return (t, s) if 0 <= t <= 1 and 0 <= s <= 1 else None


def _meet3(P1, P2, Q1, Q2):
    u, w, rr = _sub(P2, P1), _sub(Q2, Q1), _sub(Q1, P1)
    n = _cross(u, w)
    if n == ZERO3:
        if _cross(rr, u) != ZERO3:
            return "parallel apart"
        return "meet at the center" if ZERO3 in (P1, P2) and ZERO3 in (Q1, Q2) else "same line"
    if _dot(rr, n) != 0:
        return "pass by"
    nn = _dot(n, n)
    t, s = _dot(_cross(rr, w), n) / nn, _dot(_cross(rr, u), n) / nn
    if not (0 <= t <= 1 and 0 <= s <= 1):
        return "pass by"
    p = _addv(P1, _mulv(t, u))
    if p == ZERO3:
        return "meet at the center"
    if t in (0, 1) or s in (0, 1):
        return "meet at an end"
    return "cross inside both"


def resolve_points(spec):
    """Named points of a drawing in the B's own frame. spec['points'] maps a name to one of:
    {"mid": [A, B]} · {"cross": [[A, B], [C, D]]} · {"at": [bulge, spine]} (numbers or "p/q" strings)."""
    pts = dict(BASE)
    notes = {}
    todo = dict(spec.get("points", {}))
    while todo:
        progress = False
        for name, how in list(todo.items()):
            refs = [x for x in (how.get("mid") or sum(how.get("cross", []), [])) if isinstance(x, str)]
            if any(r not in pts for r in refs):
                continue
            if "mid" in how:
                a, b = (pts[x] for x in how["mid"])
                pts[name] = ((a[0] + b[0]) / 2, (a[1] + b[1]) / 2)
            elif "cross" in how:
                (a, b), (c, d) = how["cross"]
                m = _meet2(pts[a], pts[b], pts[c], pts[d])
                if m is None or m == "parallel":
                    raise ValueError(f"{name}: {a}-{b} and {c}-{d} do not cross inside both")
                t, s = m
                pts[name] = (pts[a][0] + t * (pts[b][0] - pts[a][0]), pts[a][1] + t * (pts[b][1] - pts[a][1]))
                notes[name] = f"{t} of the way along {a}-{b}, {s} along {c}-{d}"
            else:
                pts[name] = tuple(F(v) for v in how["at"])
            del todo[name]
            progress = True
        if not progress:
            raise ValueError("unknown point names in: " + ", ".join(todo))
    return pts, notes


def area(poly):
    """Exact area of a polygon given by local points in order."""
    n = len(poly)
    return abs(sum(poly[i][0] * poly[(i + 1) % n][1] - poly[(i + 1) % n][0] * poly[i][1] for i in range(n))) / 2


def evaluate(spec, r=None):
    """Everything the tools can say exactly about a drawing inside one B (and its 24 positions)."""
    pts, notes = resolve_points(spec)
    lines = [tuple(l) for l in spec.get("lines", [])]
    shapes = [tuple(s) for s in spec.get("shapes", [])]
    P = positions()
    out = {"points": {}, "lines_in_one_B": [], "shapes": [], "across_positions": {}, "worlds": None}
    dots = [to3d(BASE["U"], s) for s in P]
    own = to3d(BASE["U"], START)
    for name, p in pts.items():
        x3 = to3d(p, START)
        road = []
        for j, u in enumerate(dots):
            if _cross(x3, u) == ZERO3:
                t = _dot(x3, u) / _dot(u, u)
                if 0 <= t <= 1:
                    road.append((j, t, u == own))
        out["points"][name] = {"local": p, "note": notes.get(name, "named point" if name in BASE else "given"),
                               "road": road}
    for (a, b), (c, d) in itertools.combinations(lines, 2):
        m = _meet2(pts[a], pts[b], pts[c], pts[d])
        if m is None:
            res = "no meeting inside both"
        elif m == "parallel":
            res = "parallel"
        else:
            t, s = m
            here = (pts[a][0] + t * (pts[b][0] - pts[a][0]), pts[a][1] + t * (pts[b][1] - pts[a][1]))
            ends = t in (0, 1) or s in (0, 1)
            res = ("meet at an end " if ends else "cross inside both ") + f"at ({here[0]}, {here[1]})"
        out["lines_in_one_B"].append((f"{a}-{b}", f"{c}-{d}", res))
    for s in shapes:
        poly = [pts[n] for n in s]
        sides = [(poly[i], poly[(i + 1) % len(poly)]) for i in range(len(poly))]
        dirs = [_sub(q, p) for p, q in sides]
        par = [(f"{s[i]}{s[(i + 1) % len(s)]}", f"{s[j]}{s[(j + 1) % len(s)]}")
               for i, j in itertools.combinations(range(len(s)), 2)
               if dirs[i][0] * dirs[j][1] - dirs[i][1] * dirs[j][0] == 0]
        out["shapes"].append(("".join(s), area(poly), par))
    segs = [(i, f"{a}-{b}", to3d(pts[a], st), to3d(pts[b], st)) for i, st in enumerate(P) for a, b in lines]
    kinds = {}
    for x, y in itertools.combinations(segs, 2):
        if x[0] == y[0]:
            continue
        k = _meet3(x[2], x[3], y[2], y[3])
        kinds[k] = kinds.get(k, 0) + 1
    out["across_positions"] = {"lines": len(segs), "pairs": sum(kinds.values()), "kinds": kinds}
    if r is not None:
        lay = road_layout(r)
        reach = lay["reach"]
        w = {}
        for name, p in pts.items():
            x3 = [float(c) for c in to3d(p, START)]
            near = [j for j, u in enumerate(dots)
                    if sum((x3[i] - float(u[i])) ** 2 for i in range(3)) ** 0.5 <= reach + 1e-12]
            road = out["points"][name]["road"]
            on_own = [t for j, t, is_own in road if is_own]
            if on_own:
                t = on_own[0]
                if t == 0:
                    where = "the center"
                elif t == 1:
                    where = "the dot itself (the inner world's center)"
                elif t < lay["entrance"]:
                    where = f"on its own road at {t}, before the entrance ({lay['entrance']})"
                elif t == lay["entrance"]:
                    where = f"on its own road at {t}: the entrance"
                else:
                    where = f"on its own road at {t}, past the entrance ({lay['entrance']})"
            else:
                where = "not on its own road"
            w[name] = {"within_reach_of": len(near), "road": where}
        out["worlds"] = {"layout": lay, "points": w}
    return out
