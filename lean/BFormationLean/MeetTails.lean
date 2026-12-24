import BFormationLean.ContactWalk

/-!
# A meeting at a link forces the tail pair u = v + 4·link

Doubled units at r = 1/5. Two pieces at one depth whose positions differ by a link l can meet
only through next digits u, v (bend points) whose residual 5·l − (u − v) the rest of the two
tails can still cancel. Each tail moves a coordinate by at most 3/4, so the residual is at most
3/2 in every coordinate (`residualOk`).

- `meet_tails`: then u = v + 4·l, for every link and every pair of bend points (finite, kernel).
- `meet_tails_count`: for every link exactly 2 pairs pass.
- `meet_tails_loop`: the residual is the same link again, so the meeting repeats one level deeper.
- `meet_colour`, `meet_walk_ge_three`: so the colour rule (`tails_opposite`) and the 3-step walk
  (`contact_walk_ge_three`) hold for every pair that passes, not only for constant tails.
- `wide_bound_fails`: with the bound widened to 5/2 another pair passes, so the bound does work.

Core Lean, no Mathlib. Not proved here: that two pieces which share a limit point must pass
`residualOk` at the next level (the tail bound 3/4 per coordinate, `DustMeet.tail_bound`, and the
step from equal limit points to the residual are by hand). Stated first by GPT as a hand argument.
-/

namespace BFormation.DustK

/-- The residual 5·l − (u − v) is at most 3/2 in every coordinate (2·|·| ≤ 3 in integers). -/
def residualOk (l u v : V) : Bool :=
  decide (2 * (5 * l.1 - (u.1 - v.1)).natAbs ≤ 3) &&
  decide (2 * (5 * l.2.1 - (u.2.1 - v.2.1)).natAbs ≤ 3) &&
  decide (2 * (5 * l.2.2 - (u.2.2 - v.2.2)).natAbs ≤ 3)

/-- The same test with the wider bound 5/2 (control). -/
def residualWide (l u v : V) : Bool :=
  decide (2 * (5 * l.1 - (u.1 - v.1)).natAbs ≤ 5) &&
  decide (2 * (5 * l.2.1 - (u.2.1 - v.2.1)).natAbs ≤ 5) &&
  decide (2 * (5 * l.2.2 - (u.2.2 - v.2.2)).natAbs ≤ 5)

/-- The pairs of bend points that pass for a link. -/
def passing (l : V) : List (V × V) :=
  digits.flatMap fun u =>
    digits.filterMap fun v => if residualOk l u v then some (u, v) else none

/-- A meeting at a link forces u = v + 4·l. -/
theorem meet_tails : ∀ l ∈ links, ∀ u ∈ digits, ∀ v ∈ digits,
    residualOk l u v = true → u = add v (four l) := by decide +kernel

/-- For every link exactly 2 pairs of bend points pass. -/
theorem meet_tails_count : ∀ l ∈ links, (passing l).length = 2 := by decide +kernel

/-- The residual of a passing pair is the link itself: the meeting repeats one level deeper. -/
theorem meet_tails_loop : ∀ l ∈ links, ∀ u ∈ digits, ∀ v ∈ digits, residualOk l u v = true →
    (5 * l.1 - (u.1 - v.1), 5 * l.2.1 - (u.2.1 - v.2.1), 5 * l.2.2 - (u.2.2 - v.2.2)) = l := by
  decide +kernel

/-- Control: with the bound 5/2 a pair passes that is not u = v + 4·l. -/
theorem wide_bound_fails : ∃ l ∈ links, ∃ u ∈ digits, ∃ v ∈ digits,
    residualWide l u v = true ∧ u ≠ add v (four l) := by decide +kernel

/-- The two bend points of a passing pair have opposite colours. -/
theorem meet_colour (l u v : V) (hl : l ∈ links) (hu : u ∈ digits) (hv : v ∈ digits)
    (h : residualOk l u v = true) : colour u ≠ colour v :=
  tails_opposite l hl u hu v hv (meet_tails l hl u hu v hv h)

/-- A walk of quarter turns between the two bend points of a passing pair has at least 3 steps. -/
theorem meet_walk_ge_three {u v : V} (l : V) (hl : l ∈ links) (hu : u ∈ digits)
    (hv : v ∈ digits) (h : residualOk l u v = true) {n : Nat} (hw : Walk u v n) : 3 ≤ n :=
  contact_walk_ge_three l hl hu hv (meet_tails l hl u hu v hv h) hw

end BFormation.DustK
