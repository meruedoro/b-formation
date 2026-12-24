"""Independent recount of the rule days, their axis-balance table and their retrace table.

Two C programs in recount/, compiled here with the system compiler into build/ (not committed):
  fresh_list.c  lists every closed tour that keeps the rule inside (no two turns about one axis in a row,
                closing turn included against the last turn). Own geometry, own overlap test. Per tour:
                closing axis == first axis?, axis counts, retraces (pairs of the 24 arcs sharing a stretch of
                circle), and whether turn 23 has the axis of turn 1.
  m2w.c         never lists a tour: running tally by visited set (Held-Karp). Each step about x multiplies by X,
                about y by Y, about z by 1, mod the prime 2^31 - 1. Evaluated at X, Y = 1..13 it gives the
                polynomials B(X, Y) (closing check) and B'(X, Y) (no closing check); interpolation reads off the
                number of days for every axis balance. Needs about 1.2 GB per run.
"B" = rule days (closing turn's axis also differs from the first turn's axis), "B'" = the same without that
check, "B' - B" = closing axis equal to first axis.

  python scripts/recount.py            listing + full weighted tally (169 runs), writes results/recount.*
  python scripts/recount.py --quick    listing + one weighted run at X = Y = 1 (totals only)
  --jobs N                             parallel runs (default 1; each m2w run needs about 1.2 GB)
"""
import argparse, json, os, shutil, subprocess, sys, time
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SRC, BUILD, RES = ROOT / "recount", ROOT / "build", ROOT / "results"
P = 2147483647
NODES = list(range(1, 14))
# Totals agreed by four counts and three methods (RECOUNT_RESULT.md, 14 Dec 2026).
KNOWN = {"B": 8848512, "B_prime": 10311360}


def compiler():
    for c in ("cc", "clang", "gcc"):
        if shutil.which(c):
            return c
    raise SystemExit("no C compiler found (cc, clang or gcc)")


def build():
    BUILD.mkdir(exist_ok=True)
    cc = compiler()
    for name in ("fresh_list", "m2w"):
        exe = BUILD / name
        src = SRC / (name + ".c")
        if not exe.exists() or exe.stat().st_mtime < src.stat().st_mtime:
            subprocess.run([cc, "-O2", "-o", str(exe), str(src), "-lm"], check=True)
    return BUILD / "fresh_list", BUILD / "m2w"


def listing(exe, jobs=1):
    """Shape table {closing==first: {(nx, ny, nz): days}}, retraces {cf: {(nx, ny, nz): {r: days}}}, seam counts."""
    with ThreadPoolExecutor(jobs) as ex:
        outs = list(ex.map(lambda k: subprocess.run([str(exe), str(k)], capture_output=True, text=True, check=True).stdout, range(6)))
    shape = {0: Counter(), 1: Counter()}
    rt = {0: {}, 1: {}}
    seam = {0: [0, 0], 1: [0, 0]}
    for out in outs:
        for line in out.splitlines():
            p = line.split()
            if p[0] == "S":
                cf, sh = int(p[1]), tuple(map(int, p[2:5]))
                shape[cf][sh] += int(p[5])
                cell = rt[cf].setdefault(sh, Counter())
                for kv in p[6:]:
                    r, c = kv.split(":")
                    cell[int(r)] += int(c)
            elif p[0] == "SEAM":
                cf = int(p[1]); seam[cf][0] += int(p[2]); seam[cf][1] += int(p[3])
    return shape, rt, seam


def weighted(exe, points, jobs=1):
    def run(xy):
        out = subprocess.run([str(exe), str(xy[0]), str(xy[1])], capture_output=True, text=True, check=True).stdout.split()
        return xy, (int(out[2]), int(out[3]))
    with ThreadPoolExecutor(jobs) as ex:
        return dict(ex.map(run, points))


def poly_coeffs(values):
    """Coefficients c0..c12 (mod P) of the polynomial of degree <= 12 taking values[i] at NODES[i]."""
    n = len(NODES)
    c = [v % P for v in values]
    for j in range(1, n):                                   # Newton divided differences
        for i in range(n - 1, j - 1, -1):
            c[i] = (c[i] - c[i - 1]) * pow(NODES[i] - NODES[i - j], P - 2, P) % P
    poly = [0] * n
    for i in range(n - 1, -1, -1):                          # expand the Newton form
        new = [0] * n
        for k in range(n):
            if poly[k]:
                if k + 1 < n:
                    new[k + 1] = (new[k + 1] + poly[k]) % P
                new[k] = (new[k] - poly[k] * NODES[i]) % P
        new[0] = (new[0] + c[i]) % P
        poly = new
    return poly


def table_from_values(vals):
    """{(x, y): value} at the 169 nodes -> {(nx, ny): coefficient}, nonzero only."""
    rows = {x: poly_coeffs([vals[(x, y)] for y in NODES]) for x in NODES}
    out = {}
    for j in range(len(NODES)):
        cx = poly_coeffs([rows[x][j] for x in NODES])
        for i, v in enumerate(cx):
            if v:
                out[(i, j)] = v
    return out


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--quick", action="store_true")
    ap.add_argument("--jobs", type=int, default=1)
    a = ap.parse_args(argv)
    t0 = time.time()
    fl, mw = build()
    shape, rt, seam = listing(fl, a.jobs)
    B, Bm = sum(shape[0].values()), sum(shape[1].values())
    lines = [f"listing       B {B:,} · B' - B {Bm:,} · B' {B + Bm:,} · "
             f"{'matches' if (B, B + Bm) == (KNOWN['B'], KNOWN['B_prime']) else 'DIFFERS FROM'} the four earlier counts"]
    lines.append(f"balance       (8, 8, 8): {shape[0][(8, 8, 8)]:,} days")
    rfree = {cf: sum(c[0] for c in rt[cf].values()) for cf in (0, 1)}
    lines.append(f"retrace-free  B {rfree[0]:,} · B' - B {rfree[1]:,}")
    lines.append(f"join          turn 23 on the axis of turn 1: {seam[0][1]:,} of {B:,} rule days · "
                 f"in B' - B: {seam[1][1]:,} of {Bm:,}")
    res = {"B": B, "B_minus": Bm, "shape_B": {str(k): v for k, v in sorted(shape[0].items())},
           "shape_B_minus": {str(k): v for k, v in sorted(shape[1].items())},
           "retraces_B": {str(k): dict(sorted(v.items())) for k, v in sorted(rt[0].items())},
           "retraces_B_minus": {str(k): dict(sorted(v.items())) for k, v in sorted(rt[1].items())},
           "join_same_axis": {"B": seam[0][1], "B_minus": seam[1][1]}}
    if a.quick:
        (bw, bpw), = weighted(mw, [(1, 1)]).values()
        lines.append(f"tally         at X = Y = 1: B {bw:,} · B' {bpw:,} · "
                     f"{'matches the listing' if (bw, bpw) == (B, B + Bm) else 'DIFFERS FROM the listing'}")
    else:
        pts = [(x, y) for x in NODES for y in NODES]
        vals = weighted(mw, pts, a.jobs)
        tb = table_from_values({k: v[0] for k, v in vals.items()})
        tbp = table_from_values({k: v[1] for k, v in vals.items()})
        tbm = {k: (tbp.get(k, 0) - tb.get(k, 0)) % P for k in set(tb) | set(tbp)}
        tbm = {k: v for k, v in tbm.items() if v}
        lb = {(x, y): v for (x, y, z), v in shape[0].items()}
        lbm = {(x, y): v for (x, y, z), v in shape[1].items()}
        same = tb == lb and tbm == lbm
        lines.append(f"tally         169 weighted runs · balance table B {len(tb)} cells, B' - B {len(tbm)} cells · "
                     f"{'identical to the listing' if same else 'DIFFERS FROM the listing'}")
        res["tally_matches_listing"] = same
    lines.append(f"time          {time.time() - t0:.0f} s")
    RES.mkdir(exist_ok=True)
    (RES / "recount.json").write_text(json.dumps(res, indent=1) + "\n")
    (RES / "recount.md").write_text("# Recount\n\n~~~\n" + "\n".join(lines) + "\n~~~\n")
    print("\n".join(lines))
    return res


if __name__ == "__main__":
    main()
