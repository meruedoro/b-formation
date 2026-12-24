"""Re-check the growth settings (check 9) and the road through the crosspoint X (check 10).
Numbering continues verify_findings.py (checks 1-8). Prints PASS/FAIL per check."""
import sys
from fractions import Fraction as F
import sympy as sp
from bformation.growth import growth_path, read_growth
from bformation.roads import road_layout, entrance_fraction, BASE, to3d
from bformation.geometry import positions

results = []
def check(name, ok, detail=""):
    results.append(ok); print(("PASS" if ok else "FAIL"), name, detail)

# 9. growth settings: depth 2 reads clean (5 tours) and depth 3 reads clean (1 tour); drawing step 25 does not
clean2 = sum(read_growth(growth_path(2, 0.19, seed=1000 * s))["clean"] for s in range(5))
d3 = read_growth(growth_path(3, 0.2, seed=0))
closed = read_growth(growth_path(2, 0.19, seed=0, closing=True))
check("9. growth settings read back", clean2 == 5 and d3["clean"] and not closed["clean"],
      f"depth 2: {clean2}/5 clean · depth 3: {d3['dots']} dots clean={d3['clean']} · step 25 drawn: {closed['forks']} forks")

# 10. the road: X = 2/3 of every dot; entrance (1-2r)/(1-r); X is the entrance only at r = 1/4
r = sp.symbols("r")
sol = sp.solve(sp.Eq((1 - 2 * r) / (1 - r), sp.Rational(2, 3)), r)
x_two_thirds = all(to3d((F(1, 3), F(1)), s) == tuple(F(2, 3) * c for c in to3d(BASE["U"], s)) for s in positions())
check("10. road through X", x_two_thirds and sol == [sp.Rational(1, 4)] and entrance_fraction(F(1, 5)) == F(3, 4)
      and road_layout(F(1, 5))["gap"] == F(1, 12), f"X = 2/3 U in 24/24 · X is the entrance only at r = {sol[0]}")

print(f"{sum(results)}/{len(results)} checks pass")
sys.exit(0 if all(results) else 1)
