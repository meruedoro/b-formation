import Mathlib

/-!
# Proposition 6: the closing turn (B formation)

A day is a closed tour of turns t₁, …, t₂₄; each tᵢ is a quarter turn about room axis aᵢ,
and no two turns in a row share an axis (the rule), for i < 24. The next world starts at the
24th position, so its first turn, seen in the room, is t₁′ = t₂₄⁻¹ · t₁ · t₂₄.

Proven here: counting the undrawn closing turn t₂₄ as a step, the rule holds across the join
t₂₃, t₂₄, t₁′ exactly when a₂₄ ≠ a₁ (the closing check). If t₂₄ is skipped, the drawn join
t₂₃, t₁′ keeps the rule exactly when a₂₃ = a₁ (given the closing check).
-/

namespace BFormation

/-- 3 × 3 integer matrices, written as functions. -/
abbrev M3 := Fin 3 → Fin 3 → ℤ

/-- Matrix product. -/
def mul (A B : M3) : M3 := fun i j => A i 0 * B 0 j + A i 1 * B 1 j + A i 2 * B 2 j

/-- The identity matrix. -/
def one : M3 := fun i j => if i = j then 1 else 0

/-- Quarter turn about room axis `a` (0 = x, 1 = y, 2 = z); `s = true` is the + direction:
+x : (x, y, z) ↦ (x, -z, y),  +y : (x, y, z) ↦ (z, y, -x),  +z : (x, y, z) ↦ (-y, x, z). -/
def qt (a : Fin 3) (s : Bool) : M3 :=
  if a = 0 then (if s then ![![1, 0, 0], ![0, 0, -1], ![0, 1, 0]] else ![![1, 0, 0], ![0, 0, 1], ![0, -1, 0]])
  else if a = 1 then (if s then ![![0, 0, 1], ![0, 1, 0], ![-1, 0, 0]] else ![![0, 0, -1], ![0, 1, 0], ![1, 0, 0]])
  else (if s then ![![0, -1, 0], ![1, 0, 0], ![0, 0, 1]] else ![![0, 1, 0], ![-1, 0, 0], ![0, 0, 1]])

/-- The axis a quarter turn leaves in place: the one diagonal entry equal to 1. -/
def axisOf (A : M3) : Fin 3 := if A 0 0 = 1 then 0 else if A 1 1 = 1 then 1 else 2

/-- A quarter turn about `c` leaves axis `c` in place and swaps the other two. -/
def swapAxis (c a : Fin 3) : Fin 3 :=
  if a = c then a else if a ≠ 0 ∧ c ≠ 0 then 0 else if a ≠ 1 ∧ c ≠ 1 then 1 else 2

/-- The quarter turn in the opposite direction undoes it. -/
theorem qt_inverse : ∀ (c : Fin 3) (t : Bool), mul (qt c (!t)) (qt c t) = one := by
  decide

/-- Each quarter turn is about the axis it is named after. -/
theorem axisOf_qt : ∀ (a : Fin 3) (s : Bool), axisOf (qt a s) = a := by
  decide

/-- Conjugating a quarter turn about `a` by a quarter turn about `c` gives a quarter turn about
`swapAxis c a`. -/
theorem conj_axis : ∀ (a c : Fin 3) (s t : Bool),
    axisOf (mul (mul (qt c (!t)) (qt a s)) (qt c t)) = swapAxis c a := by
  decide

/-- **Proposition 6.** With the closing turn t₂₄ counted as a step, the rule holds across the
join t₂₃, t₂₄, t₁′ if and only if a₂₄ ≠ a₁. -/
theorem prop6 : ∀ (a₁ a₂₃ a₂₄ : Fin 3) (s₁ t : Bool), a₂₃ ≠ a₂₄ →
    ((a₂₃ ≠ a₂₄ ∧ a₂₄ ≠ axisOf (mul (mul (qt a₂₄ (!t)) (qt a₁ s₁)) (qt a₂₄ t))) ↔ a₂₄ ≠ a₁) := by
  decide

/-- **Drawn join.** With the closing check (a₂₄ ≠ a₁, a₂₃ ≠ a₂₄) and the closing turn skipped,
t₂₃ and t₁′ are about different axes if and only if a₂₃ = a₁. -/
theorem drawn_join : ∀ (a₁ a₂₃ a₂₄ : Fin 3) (s₁ t : Bool), a₂₃ ≠ a₂₄ → a₂₄ ≠ a₁ →
    (a₂₃ ≠ axisOf (mul (mul (qt a₂₄ (!t)) (qt a₁ s₁)) (qt a₂₄ t)) ↔ a₂₃ = a₁) := by
  decide

/-- **Without the closing check** (a₂₄ = a₁), the drawn join always keeps the rule. -/
theorem drawn_join_no_check : ∀ (a₁ a₂₃ : Fin 3) (s₁ t : Bool), a₂₃ ≠ a₁ →
    a₂₃ ≠ axisOf (mul (mul (qt a₁ (!t)) (qt a₁ s₁)) (qt a₁ t)) := by
  decide

end BFormation
