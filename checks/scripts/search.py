"""Search (floating-point, tolerance 1e-9) for size ratios r at which two different addresses land on one point at depth k.

Collision at depth k  <=>  d1 + r*d2 + ... + r**(k-1)*dk = 0 with d1 != 0,
where every d is the difference of two bend points (coordinates doubled to integers).

Step 1  candidates: real roots, inside the search interval, of polynomials whose
        coefficients are possible coordinate differences (any collision is such a root).
Step 2  confirm: depth-first search for an actual sequence of difference vectors that cancels,
        pruned by the largest shift the remaining levels can still make.
Step 3  settle: the witness must have an exact common polynomial with a root strictly inside the interval.
Roots closer than NEAR to each other or to an end of the interval are not told apart.
Every reported ratio comes with its witness sequence."""
import itertools, os, sys
from pathlib import Path
import numpy as np
import sympy as sp

ROOT = Path(__file__).resolve().parents[1]
CORE = Path(os.environ.get("BF_CORE", ROOT.parent)).resolve()
sys.path.insert(0, str(CORE))
from bformation import positions, bend_point  # noqa: E402

POINTS = [bend_point(s) for s in positions()]
DIFFS = sorted({tuple(int(round((a - b) * 2)) for a, b in zip(p, q)) for p in POINTS for q in POINTS})
NONZERO = [d for d in DIFFS if any(d)]
VALUES = sorted({c for d in DIFFS for c in d})
MAXC = max(abs(v) for v in VALUES)
_DN = np.array(DIFFS, float)


NEAR = 1e-7                      # below this distance two roots are not told apart
_R = sp.symbols("r")


def merge_close(values, tol=1e-8):
    """Collapse values closer than tol into their mean. A repeated root (such as 0.5) can come back
    from np.roots as several nearly equal numbers; rounding alone can split them across a rounding edge."""
    groups = []
    for v in sorted(values):
        if groups and v - groups[-1][-1] <= tol:
            groups[-1].append(v)
        else:
            groups.append([v])
    return [sum(g) / len(g) for g in groups]


def candidates(k, lo, hi):
    """Real roots in (lo, hi) of every polynomial c0 + c1 r + ... + c(k-1) r^(k-1), each c in VALUES."""
    out = set()
    for co in itertools.product(VALUES, repeat=k):
        poly = list(co[::-1])
        while poly and poly[0] == 0:
            poly.pop(0)
        if len(poly) < 2:
            continue
        for z in np.roots(poly):
            if abs(z.imag) < 1e-10 and lo < z.real < hi:
                out.add(float(z.real))
    return merge_close(out)


def witness(r, k, tol=1e-9):
    """A sequence of k difference vectors that cancels at r (first one nonzero), or None."""
    tails = [MAXC * sum(r ** i for i in range(j, k)) for j in range(k + 1)]

    def dfs(j, s, path):
        if j == k:
            return path if np.all(np.abs(s) < tol) else None
        cand = s + (r ** j) * _DN
        for i in np.nonzero(np.all(np.abs(cand) <= tails[j + 1] + tol, axis=1))[0]:
            w = dfs(j + 1, cand[i], path + [DIFFS[i]])
            if w:
                return w
        return None

    for d1 in NONZERO:
        s = np.array(d1, float)
        if np.all(np.abs(s) <= tails[1] + tol):
            w = dfs(1, s, [d1])
            if w:
                return w
    return None


def exact_root(w, r):
    """The real root nearest r, within NEAR, of the polynomial shared by all coordinates of the witness, or None."""
    polys = [sp.Poly([d[i] for d in w][::-1], _R) for i in range(3)]
    g = sp.Poly(0, _R)
    for p in polys:
        g = sp.gcd(g, p)
    if g.degree() < 1:
        return None
    near = [x for x in sp.real_roots(g) if abs(float(x) - r) < NEAR]
    return min(near, key=lambda x: abs(float(x) - r)) if near else None


def colliding(k, lo, hi):
    """All colliding ratios in (lo, hi) at depth k, each with its witness."""
    found = []
    for r in candidates(k, lo, hi):
        w = witness(r, k)
        if w:
            x = exact_root(w, r)
            if x is None:
                raise ArithmeticError(f"undecided near r = {r}: the witness cancels only approximately")
            if sp.Rational(lo) < x < sp.Rational(hi):      # floats are exact binary fractions
                found.append((float(x), w))
    return found
