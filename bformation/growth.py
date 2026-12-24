"""Inward growth drawn as one connected path, and a reader that reads such a path back from its picture alone.

Settings of the model (each follows from its description, and was tested by reading the picture back):
  world_end    a world ends at its 24th shot; step 25 (the collision) is not drawn       closing=False
  next start   each world starts where the previous one ended, its turn order turned to fit (forced by one path)
  orientation  inner worlds keep their own orientation; a parent's turn does not carry them    orientation="fixed"
  time order   each world finishes its 24 shots before its parent's next step                 time_order="worlds_first"
The other values exist only for comparison.
Open: whether every world uses one turn order (turned to fit) or its own; both read cleanly.
  order="same"     one tour for every inner world, turned to fit
  order="address"  each world its own tour, keyed by its address: the world at an address is always the
                   same world, so drawing deeper never changes a world that is already there
  order="own"      each world its own tour, handed out in visiting order. A world's tour then changes with the depth
                   drawn; kept unchanged so that earlier results can be reproduced

Reader: knows the start and the shape of a quarter step at each level; uses each drawn stroke once.
A fork = more than one unused stroke leads on from a dot. A hidden step = the true next dot is not reachable by an
unused, fully drawn quarter step."""
import math
from .geometry import TURNS, START, turn, bend_point, _rot
from .tours import build_tour

_E = ((1, 0, 0), (0, 1, 0), (0, 0, 1))
_NB = 2880                       # angle bins per circle
_SAMPLES = 24                    # samples checked along a candidate quarter step


def _mat(axis, sign):
    return tuple(zip(*[_rot(e, axis, sign) for e in _E]))          # rows of the turn's matrix


def _mul(A, B):
    return tuple(tuple(sum(A[i][k] * B[k][j] for k in range(3)) for j in range(3)) for i in range(3))


def _tr(A):
    return tuple(zip(*A))


def _app(A, v):
    return tuple(sum(A[i][k] * v[k] for k in range(3)) for i in range(3))


_ROT = {t: _mat(*t) for t in TURNS}
_GROUP = [((1, 0, 0), (0, 1, 0), (0, 0, 1))]
for _G in _GROUP:
    for _R in _ROT.values():
        _H = _mul(_R, _G)
        if _H not in _GROUP:
            _GROUP.append(_H)
assert len(_GROUP) == 24


def _as_turn(Mx):
    return next(t for t, R in _ROT.items() if R == Mx)


def _blade(G, st):
    return (_app(G, st[0]), _app(G, st[1]))


def _key(p):
    return tuple(round(c, 6) + 0.0 for c in p)


def _add(a, b, k=1.0):
    return tuple(a[i] + k * b[i] for i in range(3))


def tour_from(seed, start, closed=False):
    """Turns of a rule tour that starts at blade `start`: the tour of `seed` (built from START), turned to fit.
    23 turns (ends at the 24th shot) or 24 (closed: the 25th step lands on the start)."""
    _, turns = build_tour(seed)
    G = next(G for G in _GROUP if _blade(G, START) == start)
    out = [_as_turn(_mul(_mul(G, _ROT[t]), _tr(G))) for t in turns]
    return out if closed else out[:23]


class Growth:
    """One connected growth path. dots[i] is the shot after step i (dots[0] = start); steps[i] = (start point,
    a point on the turning line, axis, sign, level)."""

    def __init__(self, depth, r, orientation="fixed"):
        self.depth, self.r, self.orientation = depth, r, orientation
        self.S = [START] * depth                                    # blade per level, in world coordinates
        self.steps, self.info, self.dots = [], {}, []
        self._note()

    def x(self):
        return tuple(sum(self.r ** i * bend_point(self.S[i])[c] for i in range(self.depth)) for c in range(3))

    def _note(self):
        k = _key(self.x())
        self.info.setdefault(k, tuple(self.S))
        self.dots.append(k)

    def center(self, L, S=None, x=None):
        """A point on the line the level-L turn rotates around."""
        S = S or self.S
        if self.orientation == "fixed":
            x = x if x is not None else tuple(sum(self.r ** i * bend_point(S[i])[c] for i in range(self.depth)) for c in range(3))
            return _add(x, bend_point(S[L]), -self.r ** L)
        return tuple(sum(self.r ** i * bend_point(S[i])[c] for i in range(L)) for c in range(3))

    def step(self, L, t):
        xs, c = self.x(), self.center(L)
        for i in range(L, self.depth if self.orientation == "carried" else L + 1):
            self.S[i] = turn(self.S[i], *t)
        self.steps.append((xs, c, t[0], t[1], L))
        self._note()


def address_index(prefix):
    """Permanent number of the world at an address prefix (its digits, outermost first): the first formation is 0,
    and the world at digit s of world w is 24 * I(w) + 1 + s. Different worlds get different numbers, at any depth."""
    i = 0
    for s in prefix:
        i = 24 * i + 1 + s
    return i


def growth_path(depth, r, seed=0, order="same", closing=False, orientation="fixed", time_order="worlds_first"):
    """The growth path. Defaults = the emerged settings. order: "same" (one base tour for every inner world, turned
    to fit), "address" (a different base tour per world, keyed by the world's address: seed + address_index) or
    "own" (a different base tour per world, in visiting order; depends on the depth drawn). time_order "lap_first"
    (depth 2 only): the first formation draws its 24 shots first, then the worlds grow (forward is the collision, so
    the parent can only step back)."""
    if order not in ("same", "own", "address"):
        raise ValueError('order must be "same", "own" or "address"')
    g = Growth(depth, r, orientation)
    counter = [seed]

    def next_seed(L, prefix=()):
        if L == 0:
            return seed
        if order == "same":
            return seed + 1
        if order == "address":
            return seed + address_index(prefix)
        counter[0] += 1
        return counter[0]

    if time_order == "lap_first":
        if depth != 2:
            raise ValueError("lap_first is defined for depth 2")
        lap = tour_from(seed, START)
        for t in lap:
            g.step(0, t)
        for w in range(24):
            for t in tour_from(next_seed(1, (w,)), g.S[1], closed=closing):
                g.step(1, t)
            if w < 23:
                a, s = lap[22 - w]
                g.step(0, (a, -s))
        return g

    def visit(L, prefix=()):
        tour = tour_from(next_seed(L, prefix), g.S[L], closed=closing)
        for k in range(24):
            if L + 1 < depth:
                visit(L + 1, prefix + (k,))
            if k < 23 or closing:
                g.step(L, tour[k])
    visit(0)
    return g


def read_growth(g):
    """Read the picture of a growth path (drawn strokes + dots, no order) and compare with the true path.
    Returns dots, steps, forks, hidden, clean."""
    dots = set(g.dots)
    circles = {}

    def circ(xs, c, j):
        e = _E[j]
        C = _add(c, e, sum((xs[i] - c[i]) * e[i] for i in range(3)))
        d = _add(xs, C, -1)
        rad = math.hypot(d[(j + 1) % 3], d[(j + 2) % 3])
        b0 = round(math.atan2(d[(j + 2) % 3], d[(j + 1) % 3]) / (2 * math.pi) * _NB)
        return (j, _key(C), round(rad, 6)), b0

    for xs, c, j, s, L in g.steps:
        ck, b0 = circ(xs, c, j)
        cov = circles.setdefault(ck, set())
        for b in range(min(b0, b0 + s * _NB // 4), max(b0, b0 + s * _NB // 4) + 1):
            cov.add(b % _NB)
    adj = {k: {} for k in dots}
    for k in dots:
        S = g.info[k]
        for L in range(g.depth):
            c = g.center(L, S, k)
            for a, sg in TURNS:
                q = _key(_add(c, _rot(_add(k, c, -1), a, sg)))
                if q not in dots or q == k:
                    continue
                ck, b0 = circ(k, c, a)
                cov = circles.get(ck)
                if cov and all(((b0 + sg * (_NB // 4) * i // _SAMPLES) % _NB) in cov for i in range(_SAMPLES + 1)):
                    adj[k][q] = L
                    adj[q][k] = L
    used, forks, hidden = set(), 0, 0
    for a, b in zip(g.dots, g.dots[1:]):
        opts = [n for n in adj[a] if frozenset((a, n)) not in used]
        if b not in opts:
            hidden += 1
        if len(opts) > 1:
            forks += 1
        used.add(frozenset((a, b)))
    return {"dots": len(dots), "steps": len(g.steps), "forks": forks, "hidden": hidden,
            "clean": forks == 0 and hidden == 0}
