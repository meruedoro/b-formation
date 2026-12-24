import Mathlib

/-! At size ratio 1/5, twice each coordinate of a bend point is one of
-3, -1, 0, 1, 3. These five digits leave five different remainders mod 5. That is the fact the
B decoder reads addresses with. -/

/-- The doubled coordinate digits of the 24 bend points. -/
def digits : List ℤ := [-3, -1, 0, 1, 3]

/-- Their remainders mod 5. -/
theorem digits_mod_five : digits.map (· % 5) = [2, 4, 0, 1, 3] := by decide

/-- The five remainders are all different. -/
theorem digits_distinct_mod_five : (digits.map (· % 5)).Nodup := by decide

#eval digits.map (· % 5)
