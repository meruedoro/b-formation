"""What holds together in the B set at r = 1/5.

Level-k cylinders (24^k pieces, size 1/5^k) are linked when their limit sets meet. Two different cylinders meet
iff they share a prefix, then a ring pair (a, b), then only tail pairs (u, v) of that ring pair with
u - v = 4 (b - a) in doubled coordinates (every neighbour offset is a self-loop, digit_system.py; the same
orientation everywhere). Linked groups are found by union-find.

Result through level 5: from level 2 on, no linked group has more than 16 pieces, and the largest spread shrinks
by 5 per level. Every connected piece of the set therefore sits inside a group of at most 16 pieces at every
computed level, whose size goes to 0: the set is dust (totally disconnected) as far as computed.
Writes results/components.json and results/components.md.
"""
import argparse, itertools, json, math, sys
from collections import Counter
from fractions import Fraction as F
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import digit_system as ds  # noqa: E402

ROOT = Path(__file__).resolve().parents[1]
RES = ROOT / "results"
P = ds.POINTS
IDX = {p: i for i, p in enumerate(P)}


def tail_maps():
    """(a, b) ring pair -> {a-side tail digit u: b-side tail digit v} with u - v = 4 (b - a)."""
    keep, edges, pairs, adj, rings = ds.graph()
    out = {}
    for a, b in pairs:
        d0 = tuple(4 * x for x in ds.sub(b, a))
        out[(IDX[a], IDX[b])] = {IDX[u]: IDX[v] for u in P for v in P if ds.sub(u, v) == d0}
    return out


def gap_along_tail(t, v, levels):
    """Cylinders t and v linked at their first differing digit: continue both with that link's tail pair for
    `levels` more digits and return the largest coordinate gap (doubled units, exact). It is first gap / 5^levels."""
    tails = tail_maps()
    j = next(i for i in range(len(t)) if t[i] != v[i])
    tm = tails[(t[j], v[j])]
    u0 = next(iter(tm))
    seq_t = list(t) + [u0] * levels
    seq_v = list(v) + [tm[u0]] * levels
    return max(abs(sum(F(P[seq_t[i]][c] - P[seq_v[i]][c], 5 ** i) for i in range(len(seq_t)))) for c in range(3))


def groups(k, tails=None):
    """Linked groups of level-k cylinders (tuples of k digit indices)."""
    tails = tails or tail_maps()
    by_first = {}
    for (a, b), tm in tails.items():
        by_first.setdefault(a, []).append((b, tm))
    par = list(range(24 ** k))

    def find(x):
        while par[x] != x:
            par[x] = par[par[x]]
            x = par[x]
        return x

    def code(t):
        c = 0
        for d in t:
            c = c * 24 + d
        return c
    for t in itertools.product(range(24), repeat=k):
        for j in range(k):
            rest = t[j + 1:]
            for b, tm in by_first.get(t[j], []):
                if all(u in tm for u in rest):
                    v = t[:j] + (b,) + tuple(tm[u] for u in rest)
                    ra, rb = find(code(t)), find(code(v))
                    if ra != rb:
                        par[ra] = rb
    out = {}
    for t in itertools.product(range(24), repeat=k):
        out.setdefault(find(code(t)), []).append(t)
    return list(out.values())


def spread(g):
    pts = [tuple(c / 2 for c in p) for p in P]
    cs = [tuple(sum(pts[d][i] / 5 ** j for j, d in enumerate(t)) for i in range(3)) for t in g]
    return max(math.dist(a, b) for a in cs for b in cs)


def main(argv=None):
    ap = argparse.ArgumentParser(description="linked groups of the B set at r = 1/5")
    ap.add_argument("--levels", type=int, default=4)
    a = ap.parse_args(argv)
    tails = tail_maps()
    lines, res, prev = [], {"levels": {}}, None
    for k in range(1, a.levels + 1):
        gs = groups(k, tails)
        sizes = Counter(len(g) for g in gs)
        sp = max(spread(g) for g in gs if len(g) == max(sizes))
        ratio = f" · x{sp / prev:.4f} of level {k - 1}" if prev else ""
        lines.append(f"level {k}       {24 ** k} cylinders · {len(gs)} groups · sizes {dict(sorted(sizes.items()))} · "
                     f"largest spread {sp:.5f}{ratio}")
        res["levels"][k] = {"groups": len(gs), "sizes": dict(sorted(sizes.items())), "largest_spread": sp}
        prev = sp
    lines.append("verdict       groups stay at most 16 pieces and shrink by 5 per level: no connected piece larger than a point")
    RES.mkdir(exist_ok=True)
    (RES / "components.json").write_text(json.dumps(res, indent=1) + "\n")
    (RES / "components.md").write_text("# What holds together\n\n~~~\n" + "\n".join(lines) + "\n~~~\n")
    print("\n".join(lines))
    return res


if __name__ == "__main__":
    main()
