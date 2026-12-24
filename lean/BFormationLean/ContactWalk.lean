import BFormationLean.ClockParity

/-!
# A walk between the two tails of a contact has at least 3 quarter turns

`ClockBound.gap_bound` takes the "3-step start" as a hypothesis (`hwalk`). Here it is proved in walk form:
a walk of quarter turns between the two tail points of a contact (u = v + 4·link) has at least 3 steps.
- It is odd: `walk_odd` with `tails_opposite` (`ClockParity`).
- It is not 1: contact tails are never one quarter turn apart (`tails_not_qturn`, finite, checked by the kernel).
Core Lean, no Mathlib. All 24 contact tail pairs are in fact exactly 3 quarter turns apart (computed outside Lean).
Not proved here: that the walk between the two tails has 23·D + b − a steps (a step of the model, by hand).
-/

namespace BFormation.DustK

/-- Contact tails are never one quarter turn apart (finite, kernel). -/
theorem tails_not_qturn : ∀ l ∈ links, ∀ u ∈ digits, ∀ v ∈ digits, u = add v (four l) →
    ∀ q ∈ qturns u, q ≠ v := by decide

/-- A walk between contact tails has at least 3 quarter turns. -/
theorem contact_walk_ge_three {u v : V} (l : V) (hl : l ∈ links) (hu : u ∈ digits) (hv : v ∈ digits)
    (huv : u = add v (four l)) {n : Nat} (hw : Walk u v n) : 3 ≤ n := by
  have hodd : n % 2 = 1 := walk_odd hw (tails_opposite l hl u hu v hv huv)
  have h1 : n ≠ 1 := by
    intro h; subst h
    cases hw with
    | cons hp hq hr =>
      cases hr with
      | nil => exact tails_not_qturn l hl u hu v hv huv v hq rfl
  omega

end BFormation.DustK
