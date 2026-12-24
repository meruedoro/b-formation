import Mathlib
import BFormationLean.Join

/-!
# Worlds that meet in space never share an address number (B formation, r = 1/5)

Doubled coordinates: a bend point 1.5 d + 0.5 b becomes 3 d + b, one of the 24 signed permutations of
(3, 1, 0). A quarter turn acts on it linearly, with the matrices `qt` of `Join.lean`.

At r = 1/5 two addresses with constant tails, (a, u, u, …) and (b, v, v, …), land on the same point exactly
when 4 (a − b) + (u − v) = 0, because 1/5 + 1/25 + … = 1/4. Their address numbers 24.s₁s₂s₃… (shot
numbers, base 24) could only be equal through a carry, 24.s 23 23 … = 24.(s+1) 0 0 …, which needs u to
be the last shot and v to be START. The last shot is one quarter turn from START, because the closing
turn takes it back to START.

Checked here by Lean: whenever 4 (a − b) + (u − v) = 0 with a ≠ b, the difference v − u is a nonzero
multiple of 4. And no two bend points whose difference is a nonzero multiple of 4 are one quarter turn
apart. So the carry never happens.
-/

namespace BFormation

/-- Apply a 3 × 3 integer matrix to a vector. -/
def app (A : M3) (v : Fin 3 → ℤ) : Fin 3 → ℤ := fun i => A i 0 * v 0 + A i 1 * v 1 + A i 2 * v 2

/-- The 24 doubled bend points: the signed permutations of (3, 1, 0). -/
def pts : List (Fin 3 → ℤ) :=
  [![-3, -1, 0], ![-3, 0, -1], ![-3, 0, 1], ![-3, 1, 0], ![-1, -3, 0], ![-1, 0, -3],
   ![-1, 0, 3], ![-1, 3, 0], ![0, -3, -1], ![0, -3, 1], ![0, -1, -3], ![0, -1, 3],
   ![0, 1, -3], ![0, 1, 3], ![0, 3, -1], ![0, 3, 1], ![1, -3, 0], ![1, 0, -3],
   ![1, 0, 3], ![1, 3, 0], ![3, -1, 0], ![3, 0, -1], ![3, 0, 1], ![3, 1, 0]]

/-- There are 24 of them, all different. -/
theorem pts_card : pts.length = 24 ∧ pts.Nodup := by
  decide

/-- A quarter turn takes bend points to bend points. -/
theorem qt_maps_pts : ∀ u ∈ pts, ∀ (a : Fin 3) (s : Bool), app (qt a s) u ∈ pts := by
  decide

/-- If constant tails meet, 4 (a − b) + (u − v) = 0, then v − u is a multiple of 4 in every coordinate. -/
theorem tail_diff_mul_four (a b u v : Fin 3 → ℤ) (h : ∀ i, 4 * (a i - b i) + (u i - v i) = 0) :
    ∀ i, (v i - u i) % 4 = 0 := by
  intro i
  have hi := h i
  omega

/-- If moreover a ≠ b, then u ≠ v. -/
theorem tail_ne (a b u v : Fin 3 → ℤ) (h : ∀ i, 4 * (a i - b i) + (u i - v i) = 0) (hab : a ≠ b) :
    u ≠ v := by
  intro huv
  apply hab
  funext i
  have hi := h i
  rw [huv] at hi
  omega

/-- **No carry.** Two different bend points whose difference is a multiple of 4 in every coordinate
are never one quarter turn apart. -/
theorem no_quarter_turn_between_tails : ∀ u ∈ pts, ∀ v ∈ pts, u ≠ v →
    (∀ i, (v i - u i) % 4 = 0) → ∀ (a : Fin 3) (s : Bool), app (qt a s) u ≠ v := by
  decide

/-- **Theorem.** If two constant-tail addresses meet in space, (a, u, u, …) and (b, v, v, …) with a ≠ b,
then u is not one quarter turn from v. Since the last shot is one quarter turn from START, the tail
digits are never (last shot, START), so the two address numbers are never equal. -/
theorem meeting_tails_not_quarter_turn (a b u v : Fin 3 → ℤ) (hu : u ∈ pts) (hv : v ∈ pts)
    (h : ∀ i, 4 * (a i - b i) + (u i - v i) = 0) (hab : a ≠ b) :
    ∀ (x : Fin 3) (s : Bool), app (qt x s) u ≠ v :=
  no_quarter_turn_between_tails u hu v hv (tail_ne a b u v h hab) (tail_diff_mul_four a b u v h)

end BFormation
