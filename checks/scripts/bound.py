"""The 1/5 guarantee, checked with exact fractions.

For a collision, f(d1) = -(r f(d2) + r^2 f(d3) + ...) for every linear map f, so
|f(d1)| < max_d |f(d)| * r/(1-r) at any finite depth (the sum stops, so the bound is strict).
If every nonzero first difference d1 has some f with |f(d1)| >= max|f| / 4, a collision
needs r/(1-r) > 1/4, i.e. r > 1/5. So every r <= 1/5 is collision-free at every finite depth."""
import itertools
from fractions import Fraction
from search import DIFFS, NONZERO

FUNCTIONALS = [f for f in itertools.product(range(-4, 5), repeat=3) if any(f)]


def dot(f, d):
    return sum(a * b for a, b in zip(f, d))


def best_ratios():
    """For each nonzero first difference: the best |f(d1)| / max|f| over the functionals, and that f."""
    maxf = {f: max(abs(dot(f, d)) for d in DIFFS) for f in FUNCTIONALS}
    out = {}
    for d1 in NONZERO:
        # best ratio; ties go to the simplest map (fewest, smallest coefficients)
        ratio, _, f = max((Fraction(abs(dot(f, d1)), maxf[f]), -sum(map(abs, f)), f) for f in FUNCTIONALS)
        out[d1] = (ratio, f)
    return out


def guarantee():
    """(worst best-ratio m, the difference where it happens, its functional, guaranteed limit m/(1+m))."""
    ratios = best_ratios()
    d1 = min(ratios, key=lambda d: ratios[d][0])
    m, f = ratios[d1]
    return m, d1, f, m / (1 + m)
