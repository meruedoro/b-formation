"""Reverse read, second method: the core's reverse reader itself on every closed tour from START.

A written proof (not included here) says: for every rule path and every prefix, the arcs that
count as drawn are exactly the drawn arcs, so the walk returns the shots in order. Here no lemma of the proof is
used: rr/rr_all.c is the core's reverse_read (25 samples per arc, tolerance 1e-6, a walk from the start), with the
geometry computed once and every picture then read with bit masks.
1. Samples: the C reader against bformation.reading.reverse_read, prefix by prefix, on random paths with and without
   the rule (the paths without the rule include misreads, so the comparison is not empty).
2. Every closed rule tour, every prefix (8,848,512 x 24 pictures). Prediction, fixed before the run: 0 misreads.
3. With --full: every closed tour without the rule (1,151,330,304), the full picture only. Prediction, fixed before
   the run: 433,202,864 read exactly (the count found before by a different route).
Writes results/reverse_read_all.json and results/reverse_read_all.md.
"""
import json, os, random, shutil, subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(Path(os.environ.get("BF_CORE", ROOT.parent)).resolve()))
from bformation.geometry import TURNS, START, turn  # noqa: E402
from bformation.reading import reverse_read, picture  # noqa: E402

SRC, BUILD, RES = ROOT / "rr", ROOT / "build", ROOT / "results"
RULE_TOURS, ALL_TOURS, READ_EXACTLY = 8848512, 1151330304, 433202864


def exe():
    BUILD.mkdir(exist_ok=True)
    out, src = BUILD / "rr_all", SRC / "rr_all.c"
    if not out.exists() or out.stat().st_mtime < src.stat().st_mtime:
        cc = shutil.which("cc") or shutil.which("gcc") or shutil.which("clang")
        subprocess.run([cc, "-O2", "-o", str(out), str(src), "-lm"], check=True)
    return str(out)


def geometry():
    return subprocess.run([exe(), "-1"], capture_output=True, text=True, check=True).stdout.strip()


def random_path(rng, rule):
    """A random path through all 24 positions from START (depth-first, random order)."""
    states, turns = [START], []

    def go():
        if len(states) == 24:
            return True
        order = list(range(6))
        rng.shuffle(order)
        for t in order:
            if rule and turns and TURNS[t][0] == TURNS[turns[-1]][0]:
                continue
            n = turn(states[-1], *TURNS[t])
            if n in states:
                continue
            states.append(n)
            turns.append(t)
            if go():
                return True
            states.pop()
            turns.pop()
        return False
    assert go()
    return states, turns


def samples(n_rule, n_free, seed=42):
    """(pictures compared, pictures where the C reader and the core's reader agree, misreads among them)."""
    rng = random.Random(seed)
    paths = [random_path(rng, True) for _ in range(n_rule)] + [random_path(rng, False) for _ in range(n_free)]
    inp = "\n".join(" ".join(map(str, t)) for _, t in paths) + "\n"
    out = subprocess.run([exe(), "-2"], input=inp, capture_output=True, text=True, check=True).stdout.strip().split("\n")
    total = agree = misreads = 0
    for (states, turns), line in zip(paths, out):
        c = line.split()
        tt = [TURNS[t] for t in turns]
        for k in range(1, 25):
            cnt, fork = reverse_read(*picture(states, tt, k))
            total += 1
            agree += f"{cnt}{'f' if fork is not None else ''}" == c[k - 1]
            misreads += cnt != k
    return total, agree, misreads


def job(first, mode):
    return [int(x) for x in subprocess.run([exe(), str(first), str(mode)], capture_output=True, text=True, check=True).stdout.split()]


def run_all(mode):
    with ThreadPoolExecutor(6) as ex:
        return list(ex.map(lambda q: job(q, mode), range(6)))


def main(full=False):
    t0 = time.time()
    lines, res = [], {}
    lines.append("geometry      " + geometry())
    total, agree, mis = samples(300, 700)
    res["samples"] = {"pictures": total, "agree": agree, "misreads": mis}
    lines.append(f"samples       C reader = core reverse_read on {agree} of {total} prefix pictures; misreads among them {mis}")
    rule = run_all(1)
    s = [sum(r[i] for r in rule) for i in range(7)]
    res["rule"] = {"per_first_turn": rule, "tours": s[0], "pictures": s[1], "misreads": s[2], "order_errors": s[3], "forks": s[4],
                   "full_reads": s[5], "all_prefixes_read": s[6]}
    lines.append(f"rule tours    {s[0]} tours x 24 prefixes = {s[1]} pictures: misreads {s[2]}, order errors {s[3]}, forks {s[4]}")
    ok = agree == total and mis > 0 and s[0] == RULE_TOURS and s[1] == 24 * RULE_TOURS and s[2] == s[3] == s[4] == 0 and s[6] == RULE_TOURS
    if full:
        free = run_all(2)
        f = [sum(r[i] for r in free) for i in range(7)]
        res["no_rule"] = {"per_first_turn": free, "tours": f[0], "full_pictures_read": f[5], "misread": f[2]}
        for q, r in enumerate(free):
            lines.append(f"no rule       first turn {q}: {r[0]} tours, full picture read exactly {r[5]}, misread {r[2]}")
        lines.append(f"no rule       {f[0]} tours, full picture read exactly {f[5]} ({100 * f[5] / f[0]:.4f}%), misread {f[2]}")
        ok = ok and f[0] == ALL_TOURS and f[5] == READ_EXACTLY and f[2] == ALL_TOURS - READ_EXACTLY
    lines.append(("verdict       the reader itself agrees with the proof: every rule tour reads at every prefix"
                  + ("; without the rule exactly 433,202,864 full pictures read" if full else "")) if ok else "verdict       FAILED")
    RES.mkdir(exist_ok=True)
    (RES / "reverse_read_all.json").write_text(json.dumps(res, indent=1) + "\n")
    (RES / "reverse_read_all.md").write_text("# Reverse read, second method: the reader itself on every tour\n\n~~~\n" + "\n".join(lines) + "\n~~~\n")
    print("\n".join(lines))
    print(f"run time {time.time() - t0:.0f} s")
    return res


if __name__ == "__main__":
    main(full="--full" in sys.argv)
