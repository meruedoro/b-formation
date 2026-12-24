"""Proof certificate: the B set at r = 1/5 is dust at every level.

Lemma. Two level-(k+1) pieces are linked (their limit sets meet) only if
  (i)  they share a parent and their last digits are a ring pair, or
  (ii) their parents are linked by a link of type (a, b) (the digits at the parents' first difference) and the
       new digits are (u, phi_ab(u)) with u one of the 2 tail digits of (a, b)  (u - phi_ab(u) = 4 (b - a)).
So the level-(k+1) groups inside the children of a level-k group G depend only on G's SHAPE: its members and
the types of its links, not on where G sits.

Certificate. Start from the root (one piece, no links), generate the child shapes, and repeat until no new shape
appears (shapes compared up to relabelling, link types kept). If two equal shapes were ever missed, the list
would only grow, never become wrong. Result: 60 shapes, none larger than 16, so at every level every linked
group has at most 16 pieces and shrinks to a point: every connected component of the set is a point.

Cross-check: the shapes predict the number of groups of each size per level; they must equal the direct
union-find counts of components.py. Standard library only (no graph package).
Writes results/dust_certificate.json and results/dust_certificate.md.
"""
import json, sys
from collections import Counter
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import digit_system as ds  # noqa: E402

ROOT = Path(__file__).resolve().parents[1]
RES = ROOT / "results"
P = ds.POINTS
IDX = {p: i for i, p in enumerate(P)}
# direct union-find counts (components.py)
DIRECT = {1: {4: 6}, 2: {4: 72, 8: 24, 16: 6}, 3: {4: 1536, 8: 672, 16: 144},
          4: {4: 36480, 8: 16320, 16: 3456}, 5: {4: 874752, 8: 392064, 16: 82944}}


def link_data():
    keep, edges, pairs, adj, rings = ds.graph()
    ring_pairs = [(IDX[a], IDX[b]) for a, b in pairs]
    phi = {}
    for a, b in pairs:
        d0 = tuple(4 * x for x in ds.sub(b, a))
        phi[(IDX[a], IDX[b])] = {IDX[u]: IDX[v] for u in P for v in P if ds.sub(u, v) == d0}
    for (a, b), m in phi.items():                     # the two orientations of a link agree
        assert {v: u for u, v in m.items()} == phi[(b, a)]
    return ring_pairs, phi


RING_PAIRS, PHI = link_data()


class Shape:
    """n members 0..n-1; lab[(i, j)] = frozenset of link types (a, b) from i to j (stored in both directions)."""

    def __init__(self, n, lab):
        self.n, self.lab = n, lab
        self.out = [[] for _ in range(n)]
        for (i, j), ls in lab.items():
            self.out[i].append((j, ls))
        self.colors = self._refine()
        self.key = (n, len(lab), tuple(sorted(Counter(self.colors).items())))

    def _refine(self):
        col = [0] * self.n
        for _ in range(self.n + 1):
            sig = [(col[i], tuple(sorted((col[j], tuple(sorted(ls))) for j, ls in self.out[i]))) for i in range(self.n)]
            ids = {s: k for k, s in enumerate(sorted(set(sig)))}
            new = [ids[s] for s in sig]
            if new == col:
                break
            col = new
        return [hash(s) for s in sig]

    def isomorphic(self, other):
        if self.key != other.key:
            return False
        n = self.n
        order = sorted(range(n), key=lambda i: (Counter(self.colors)[self.colors[i]], i))
        m, used = {}, set()

        def ok(i, j):
            if self.colors[i] != other.colors[j]:
                return False
            for x, y in m.items():
                if self.lab.get((i, x)) != other.lab.get((j, y)) or self.lab.get((x, i)) != other.lab.get((y, j)):
                    return False
            return True

        def bt(k):
            if k == n:
                return True
            i = order[k]
            for j in range(n):
                if j not in used and ok(i, j):
                    m[i] = j
                    used.add(j)
                    if bt(k + 1):
                        return True
                    del m[i]
                    used.discard(j)
            return False
        return bt(0)


def children(s):
    """The child shapes of shape s (components of the children of its members)."""
    lab = {}

    def add(x, y, a, b):
        lab.setdefault((x, y), set()).add((a, b))
        lab.setdefault((y, x), set()).add((b, a))
    for i in range(s.n):
        for a, b in RING_PAIRS:                          # (i) siblings, ring pair at the last digit
            add((i, a), (i, b), a, b)
    for (i, j), ls in lab_items(s):
        for a, b in ls:                                  # (ii) inherited links, tail digits
            for u, v in PHI[(a, b)].items():
                add((i, u), (j, v), a, b)
    nodes = [(i, x) for i in range(s.n) for x in range(24)]
    nbr = {v: [] for v in nodes}
    for (x, y) in lab:
        nbr[x].append(y)
    seen, out = set(), []
    for v in nodes:
        if v in seen:
            continue
        comp, stack = [], [v]
        seen.add(v)
        while stack:
            w = stack.pop()
            comp.append(w)
            for z in nbr[w]:
                if z not in seen:
                    seen.add(z)
                    stack.append(z)
        ren = {w: k for k, w in enumerate(sorted(comp))}
        out.append(Shape(len(comp), {(ren[x], ren[y]): frozenset(ls) for (x, y), ls in lab.items() if x in ren}))
    return out


def lab_items(s):
    return s.lab.items()


def closure(limit=1000):
    shapes = [Shape(1, {})]
    buckets = {shapes[0].key: [0]}

    def find(sh):
        for k in buckets.get(sh.key, []):
            if shapes[k].isomorphic(sh):
                return k
        shapes.append(sh)
        buckets.setdefault(sh.key, []).append(len(shapes) - 1)
        return len(shapes) - 1
    trans, todo = {}, [0]
    while todo:
        s = todo.pop()
        if s in trans:
            continue
        kids = Counter(find(c) for c in children(shapes[s]))
        trans[s] = kids
        todo += [k for k in kids if k not in trans]
        if len(shapes) > limit:
            raise RuntimeError("no closure within %d shapes" % limit)
    return shapes, trans


def predict(shapes, trans, levels):
    N, out = Counter({0: 1}), {}
    for k in range(1, levels + 1):
        M = Counter()
        for s, n in N.items():
            for t, m in trans[s].items():
                M[t] += n * m
        N = M
        c = Counter()
        for s, n in N.items():
            c[shapes[s].n] += n
        out[k] = dict(sorted(c.items()))
    return out


def main():
    shapes, trans = closure()
    sizes = Counter(sh.n for sh in shapes[1:])
    pred = predict(shapes, trans, 8)
    lines = [f"shapes        {len(shapes) - 1} (closed) · sizes {dict(sorted(sizes.items()))} · largest {max(sizes)}"]
    for k, c in pred.items():
        tot = sum(s * n for s, n in c.items())
        check = ("= direct count" if c == DIRECT[k] else "DIFFERS from direct count") if k in DIRECT else "prediction"
        lines.append(f"level {k}       {c} · pieces {tot} = 24^{k}: {'yes' if tot == 24 ** k else 'NO'} · {check}")
    proven = max(sizes) <= 16 and all(pred[k] == DIRECT[k] for k in DIRECT)
    lines.append("verdict       every linked group at every level has at most 16 pieces: the set at 1/5 is dust"
                 if proven else "verdict       certificate FAILED")
    res = {"shapes": len(shapes) - 1, "sizes": dict(sizes), "predicted": {str(k): v for k, v in pred.items()},
           "direct": {str(k): v for k, v in DIRECT.items()}, "proven": proven}
    RES.mkdir(exist_ok=True)
    (RES / "dust_certificate.json").write_text(json.dumps(res, indent=1) + "\n")
    (RES / "dust_certificate.md").write_text("# Dust certificate\n\n~~~\n" + "\n".join(lines) + "\n~~~\n")
    print("\n".join(lines))
    return res


if __name__ == "__main__":
    main()
