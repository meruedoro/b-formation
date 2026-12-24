"""Re-check the key findings with exact and numeric tools (numpy, sympy). Prints PASS/FAIL per check."""
import itertools, math, sys
import numpy as np, sympy as sp
from bformation import positions, bend_point, overlap_check

P = np.array([bend_point(s) for s in positions()])
DIFF = {tuple(int(round(c)) for c in (p - q) * 2) for p in P for q in P}   # doubled coordinate differences
results = []
def check(name, ok, detail=""):
    results.append(ok); print(("PASS" if ok else "FAIL"), name, detail)

# 1. depth 2: exactly 1/4, 1/3, 1/2, 2/3, 3/4 collide among p/q with q <= 12
hits = sorted({sp.Rational(p, q) for q in range(2, 13) for p in range(1, q) if overlap_check(p / q, 2)["collides"]})
check("depth-2 colliding fractions", [str(h) for h in hits] == ["1/4", "1/3", "1/2", "2/3", "3/4"], str([str(h) for h in hits]))

# 2. golden ratio collides exactly at depth 3: -6 + 6r + 6r^2 = 0 using real difference vectors
r = (sp.sqrt(5) - 1) / 2
d0, d1, d2 = (-6, -2, 0), (6, 2, 0), (6, 2, 0)
exact_zero = all(sp.simplify(d0[i] + r * d1[i] + r ** 2 * d2[i]) == 0 for i in range(3))
check("1/phi collides at depth 3 (exact algebra)", exact_zero and all(d in DIFF for d in (d0, d1, d2)))

# 3. depth 3: colliding ratios in [0.10, 0.75] come from small quadratics; count and smallest
def collides3(x, tol=1e-9):
    D = np.array(sorted(DIFF), float); nz = D[np.any(D != 0, axis=1)]
    left = {tuple(np.round((a + x * b) / tol).astype(np.int64)) for a in nz for b in D}
    return any(tuple(np.round(-(x * x * c) / tol).astype(np.int64)) in left for c in D)
cands = set()
for a, b, c in itertools.product(range(-6, 7), repeat=3):
    if c == 0:
        if b and 0.10 <= -a / b <= 0.75: cands.add(round(-a / b, 12))
        continue
    disc = b * b - 4 * a * c
    if disc < 0: continue
    for sgn in (1, -1):
        x = (-b + sgn * math.sqrt(disc)) / (2 * c)
        if 0.10 <= x <= 0.75: cands.add(round(x, 12))
found = sorted(x for x in cands if collides3(x))
check("depth-3 colliding ratios in [0.10, 0.75]", len(found) == 41, f"{len(found)} found")
check("smallest depth-3 colliding ratio = (sqrt2 - 1)/2", abs(found[0] - (math.sqrt(2) - 1) / 2) < 1e-9, f"{found[0]:.6f}")

# 4. the 1/7 guarantee: worst-case tail 3r/(1-r) stays below the smallest first difference 0.5
check("guarantee holds at 0.14", 3 * 0.14 / (1 - 0.14) < 0.5)
check("0.14 collision-free at depth 3", not overlap_check(0.14, 3)["collides"])

# 5. the sharp guarantee: every r <= 1/5 is collision-free at every finite depth (exact fractions)
from fractions import Fraction
FS = [f for f in itertools.product(range(-2, 3), repeat=3) if any(f)]
dotf = lambda f, d: sum(a * b for a, b in zip(f, d))
MAXF = {f: max(abs(dotf(f, d)) for d in DIFF) for f in FS}
worst = min(max(Fraction(abs(dotf(f, d1)), MAXF[f]) for f in FS) for d1 in DIFF if any(d1))
check("1/5 guarantee (exact)", worst == Fraction(1, 4), f"worst ratio {worst}")

# 6. and it is tight: at depth 5 the witness (-1,-1,0),(4,4,0)x4 collides at the root of 4r^4+4r^3+4r^2+4r-1, just above 1/5
r5 = sp.symbols("r")
wit = [(-1, -1, 0)] + [(4, 4, 0)] * 4
poly = sp.expand(sum(w[0] * r5 ** j for j, w in enumerate(wit)))
roots = [x for x in sp.Poly(poly, r5).real_roots() if 0 < x < 1]
check("depth-5 collision just above 1/5", all(w in DIFF for w in wit) and len(roots) == 1 and 0.2 < float(roots[0]) < 0.2003,
      f"{float(roots[0]):.6f}")
print(f"{sum(results)}/{len(results)} checks pass")
sys.exit(0 if all(results) else 1)
