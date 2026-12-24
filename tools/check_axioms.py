"""Check the output of lean/Audit.lean: every listed theorem must appear, with only Lean's standard axioms.

usage: python3 tools/check_axioms.py audit.txt lean/Audit.lean"""
import re, sys

ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
out, names = open(sys.argv[1]).read(), re.findall(r"^#print axioms (\S+)", open(sys.argv[2]).read(), re.M)
found = {n: set() for n in re.findall(r"'(\S+)' does not depend on any axioms", out)}
for n, ax in re.findall(r"'(\S+)' depends on axioms: \[([^\]]*)\]", out):
    found[n] = {a.strip() for a in ax.split(",")}
missing = [n for n in names if n not in found]
extra = {n: sorted(a - ALLOWED) for n, a in found.items() if a - ALLOWED}
print(f"{len(names)} theorems listed, {len(names) - len(missing)} reported, "
      f"{sum(not a for a in found.values())} need no axiom at all")
if "error" in out or missing or extra or not names:
    sys.exit(f"FAIL missing {missing} · not allowed {extra} · 'error' in output: {'error' in out}")
print("OK: only", ", ".join(sorted(ALLOWED)))
