"""The B at r = 1/5 as a digit system: which worlds touch, where, and the dimension.

Doubled coordinates: the 24 bend points are the signed permutations of (3, 1, 0). Two worlds of one level meet
(in the limit) iff their relative offset T (doubled, in units of the world size) can be followed forever,
T -> 5 (T - d) with d = difference of two bend points, while staying in the box |T_i| <= 7.5
(the set lies in |x_i| <= 3/2 / (1 - 1/5) = 1.875). This is the neighbour graph of Bandt and Graf (1992).
Writes results/digit_system.json and results/digit_system.md.
"""
import itertools, json, math
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
RES = ROOT / "results"
POINTS = sorted({tuple(s * v for s, v in zip(sg, pm)) for pm in itertools.permutations((3, 1, 0))
                 for sg in itertools.product((1, -1), repeat=3)})
BOX = 7.5


def sub(a, b):
    return tuple(x - y for x, y in zip(a, b))


DIFF_COUNT = {}
for _a in POINTS:
    for _b in POINTS:
        _d = sub(_a, _b)
        DIFF_COUNT[_d] = DIFF_COUNT.get(_d, 0) + 1


def steps(T):
    """Bounded next offsets of T, with the digit difference that leads there."""
    for d in DIFF_COUNT:
        U = tuple(5 * x for x in sub(T, d))
        if all(abs(u) <= BOX for u in U):
            yield d, U


def neighbour_offsets():
    """Offsets with an infinite bounded path: the pairs of worlds that meet in the limit."""
    start = {tuple(5 * x for x in d) for d in DIFF_COUNT if any(d)}
    nodes = {T for T in start if all(abs(x) <= BOX for x in T)}
    frontier = list(nodes)
    while frontier:
        new = []
        for T in frontier:
            for _, U in steps(T):
                if U not in nodes:
                    nodes.add(U)
                    new.append(U)
        frontier = new
    keep = set(nodes)
    while True:
        k2 = {T for T in keep if any(U in keep for _, U in steps(T))}
        if k2 == keep:
            return keep
        keep = k2


def graph():
    keep = neighbour_offsets()
    edges = {T: [(d, U, DIFF_COUNT[d]) for d, U in steps(T) if U in keep] for T in keep}
    pairs = [(a, b) for a in POINTS for b in POINTS if a != b and tuple(5 * x for x in sub(b, a)) in keep]
    adj = {a: sorted(b for x, b in pairs if x == a) for a in POINTS}
    rings, seen = [], set()
    for a in POINTS:
        if a in seen:
            continue
        ring = [a]
        seen.add(a)
        while True:
            nxt = [b for b in adj[ring[-1]] if b not in seen]
            if not nxt:
                break
            ring.append(nxt[0])
            seen.add(nxt[0])
        rings.append(ring)
    return keep, edges, pairs, adj, rings


def main():
    keep, edges, pairs, adj, rings = graph()
    self_loops = all(len(e) == 1 and e[0][1] == T for T, e in edges.items())
    loop_mult = sorted({e[0][2] for e in edges.values()})
    rho = loop_mult[0] if self_loops and len(loop_mult) == 1 else None
    faces = []
    for ring in rings:
        fixed = [i for i in range(3) if len({p[i] for p in ring}) == 1 and abs(ring[0][i]) == 3]
        faces.append("xyz"[fixed[0]] + ("=+3/2" if ring[0][fixed[0]] > 0 else "=-3/2") if len(fixed) == 1 else "?")
    lines = [
        f"offsets       {len(keep)} neighbour offsets · zero offset (exact overlap): {'yes' if (0, 0, 0) in keep else 'no'}",
        f"loops         every offset leads only back to itself: {'yes' if self_loops else 'no'} · digit pairs per step: {loop_mult}",
        f"touching      {len(pairs)} ordered pairs of worlds · partners per world: {sorted({len(v) for v in adj.values()})}",
        f"rings         {len(rings)} rings of {sorted({len(r) for r in rings})} · faces {' '.join(sorted(faces))}",
        f"contact set   dimension log {rho} / log 5 = {math.log(rho) / math.log(5):.6f}" if rho else "contact set   not a single loop type",
        f"B set         dimension log 24 / log 5 = {math.log(24) / math.log(5):.6f} (open set condition: finite offsets, no zero offset)",
    ]
    res = {"offsets": sorted(keep), "pairs": len(pairs), "rings": [[list(p) for p in r] for r in rings],
           "faces": faces, "loop_digit_pairs": loop_mult, "zero_offset": (0, 0, 0) in keep,
           "contact_dimension": math.log(rho) / math.log(5) if rho else None, "set_dimension": math.log(24) / math.log(5)}
    RES.mkdir(exist_ok=True)
    (RES / "digit_system.json").write_text(json.dumps(res, indent=1) + "\n")
    (RES / "digit_system.md").write_text("# Digit system at r = 1/5\n\n~~~\n" + "\n".join(lines) + "\n~~~\n")
    print("\n".join(lines))
    return res


if __name__ == "__main__":
    main()
