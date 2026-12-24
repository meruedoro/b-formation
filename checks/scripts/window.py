"""Inside the window 0.1827 < r < 1/5: how close the worlds come.

Worlds of the first level: a + rK, a one of the 24 bend points p (signed permutations of (3/2, 1/2, 0)).
1. Ring neighbours (same spine, bulge a quarter turn apart; the 24 closest pairs of bend points) are exactly
   gap(r) = (1 - 5r) / (sqrt 2 (1 - r)) apart. Lower bound: along the direction of b - a the bend points spread over
   a width 4, so the worlds are separated by 1 - 4r/(1-r) along f = 2(b - a), |f| = sqrt 2. Upper bound: the
   constant-tail points a + u r/(1-r), b + v r/(1-r) with u - v = 4(b - a). Both checked in exact fractions.
2. Every other pair is farther: its bend points are at least 1 apart and each world lies within r sqrt(5/2)/(1-r)
   of its bend point. The next pairs (same spine, opposite bulge) are exactly (1 - 4r)/(1 - r) apart, checked in
   exact fractions the same way and by a branch-and-bound search with guaranteed bounds.
3. The window's lower edge is R_SEPARATE = D_MIN/(2 R_CORE + D_MIN) = 1/(1 + 2 sqrt 5): where the round envelopes
   (radius r R_CORE/(1-r)) of ring neighbours start to overlap. The worlds themselves stay gap(r) apart.
Writes results/window.json and results/window.md.
"""
import heapq, itertools, json, math
from fractions import Fraction as F
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parents[1]
RES = ROOT / "results"
PTS = sorted({tuple(F(s * v, 2) for s, v in zip(sg, pm)) for pm in itertools.permutations((3, 1, 0))
              for sg in itertools.product((1, -1), repeat=3)})
R_LIST = [F(1, 10), F(1, 6), F(9, 50), F(1827, 10000), F(19, 100), F(199, 1000), F(1, 5)]


def sub(x, y):
    return tuple(a - b for a, b in zip(x, y))


def dot(x, y):
    return sum(a * b for a, b in zip(x, y))


def ring(a, b):
    """Same face coordinate +-3/2 and the other two differ by (1/2, 1/2) in size."""
    return sorted(abs(c) for c in sub(b, a)) == [0, F(1, 2), F(1, 2)] and \
        any(a[i] == b[i] and abs(a[i]) == F(3, 2) for i in range(3))


def opposite(a, b):
    """Same spine, bulge a half turn apart: differ by 1 in one coordinate."""
    return sorted(abs(c) for c in sub(b, a)) == [0, 0, 1]


def exact_gap(a, b, r, k):
    """Lower bound along f = (b - a) / |b - a|^2 scaled, and upper bound from constant tails with u - v = k (b - a).
    Returns (lower_along_f / |f|, upper^2) in exact form: (separation, f.f, upper squared)."""
    d = sub(b, a)
    f = tuple(c / dot(d, d) for c in d)                     # f(d) = 1
    width = (max(dot(f, p) for p in PTS) - min(dot(f, p) for p in PTS)) / (1 - r)
    sep = dot(f, d) - r * width
    tails = [(u, v) for u in PTS for v in PTS if sub(u, v) == tuple(k * c for c in d)]
    u, v = tails[0]
    pa = tuple(x + y * r / (1 - r) for x, y in zip(a, u))
    pb = tuple(x + y * r / (1 - r) for x, y in zip(b, v))
    return sep, dot(f, f), dot(sub(pa, pb), sub(pa, pb)), len(tails)


def check_ring_formula():
    pairs = [(a, b) for a in PTS for b in PTS if ring(a, b)]
    ok = len(pairs) == 48
    for r in R_LIST:
        g = (1 - 5 * r) / (1 - r)
        for a, b in pairs:
            sep, ff, up2, nt = exact_gap(a, b, r, 4)
            ok &= sep == g and ff == 2 and up2 == g * g / 2 and nt == 2
    return ok, len(pairs)


def check_opposite_formula():
    pairs = [(a, b) for a in PTS for b in PTS if opposite(a, b)]
    ok = len(pairs) == 24
    for r in R_LIST:
        g = (1 - 4 * r) / (1 - r)
        for a, b in pairs:
            sep, ff, up2, nt = exact_gap(a, b, r, 3)
            ok &= sep == g and ff == 1 and up2 == g * g and nt >= 1
    return ok, len(pairs)


def nonring_lower_bound(r):
    """Every non-ring pair of bend points is >= 1 apart (exact); worlds lie within r sqrt(5/2)/(1-r) of their point."""
    dmin = min(dot(sub(a, b), sub(a, b)) for a in PTS for b in PTS if a != b and not ring(a, b))
    return math.sqrt(dmin) - 2 * float(r) * math.sqrt(2.5) / (1 - float(r)), dmin


def bnb_distance(a, b, r, tol=1e-6, maxit=100000):
    """Guaranteed bounds (lower, upper) on dist(a + rK, b + rK) by branch and bound (floating point)."""
    P = np.array([[float(c) for c in p] for p in PTS])
    rad = lambda k: r ** k * math.sqrt(2.5) / (1 - r)
    a, b = np.array([float(c) for c in a]), np.array([float(c) for c in b])
    best = np.inf
    heap = [(float(np.linalg.norm(a - b)) - 2 * rad(1), 1, tuple(a), tuple(b))]
    it = 0
    while heap and heap[0][0] < best - tol and it < maxit:
        lo, k, x, y = heapq.heappop(heap)
        it += 1
        cx, cy = np.array(x) + r ** k * P, np.array(y) + r ** k * P
        lows = np.linalg.norm(cx[:, None, :] - cy[None, :, :], axis=2) - 2 * rad(k + 1)
        px, py = cx + r ** (k + 1) * P / (1 - r), cy + r ** (k + 1) * P / (1 - r)
        best = min(best, float(np.linalg.norm(px[:, None, :] - py[None, :, :], axis=2).min()))
        for i, j in zip(*np.where(lows < best - tol)):
            heapq.heappush(heap, (float(lows[i, j]), k + 1, tuple(cx[i]), tuple(cy[j])))
    return (heap[0][0] if heap else best), best


def main():
    lines, res = [], {}
    ok1, n1 = check_ring_formula()
    lines.append(f"ring gap      (1-5r)/(sqrt2 (1-r)) exact for all {n1} ring pairs at {len(R_LIST)} values of r: {'yes' if ok1 else 'NO'}")
    ok2, n2 = check_opposite_formula()
    lines.append(f"next pairs    (1-4r)/(1-r) exact for all {n2} opposite-bulge pairs: {'yes' if ok2 else 'NO'}")
    lb, dmin = nonring_lower_bound(F(1, 5))
    edge = 1 / (1 + 2 * math.sqrt(5))
    gap_edge = (1 - 5 * edge) / (math.sqrt(2) * (1 - edge))
    lines.append(f"others        non-ring bend points >= {math.sqrt(dmin):.0f} apart -> worlds >= {lb:.4f} apart for r <= 1/5 "
                 f"> ring gap <= {gap_edge:.4f} in the window: {'yes' if lb > gap_edge else 'NO'}")
    a, b = (F(-3, 2), F(-1, 2), F(0)), (F(-3, 2), F(1, 2), F(0))
    for r in (0.1827, 0.19, 0.199):
        lo, up = bnb_distance(a, b, r)
        lines.append(f"r = {r:<6}    ring gap {(1 - 5 * r) / (math.sqrt(2) * (1 - r)):.5f} · opposite pair by search "
                     f"[{lo:.5f}, {up:.5f}] · formula {(1 - 4 * r) / (1 - r):.5f}")
    lines.append(f"lower edge    R_SEPARATE = 1/(1 + 2 sqrt5) = {edge:.6f} · ring gap there (1 - 2/sqrt5)/sqrt2 = {gap_edge:.6f}")
    dists = sorted({dot(sub(p, q), sub(p, q)) for p in PTS for q in PTS if p != q})[:3]
    th = [round(math.sqrt(d) / (2 * math.sqrt(2.5) + math.sqrt(d)), 4) for d in map(float, dists)]
    lines.append(f"envelopes     overlap thresholds of the three closest distances: {th} (only ring pairs inside the window)")
    res.update({"ring_formula": ok1, "opposite_formula": ok2, "nonring_lower_bound": lb, "edge": edge,
                "gap_at_edge": gap_edge, "envelope_thresholds": th})
    RES.mkdir(exist_ok=True)
    (RES / "window.json").write_text(json.dumps(res, indent=1) + "\n")
    (RES / "window.md").write_text("# Inside the window\n\n~~~\n" + "\n".join(lines) + "\n~~~\n")
    print("\n".join(lines))
    return res


if __name__ == "__main__":
    main()
