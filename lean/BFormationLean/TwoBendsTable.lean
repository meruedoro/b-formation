/-!
# The finite table behind Theorems A and B (two bends read as a whole; the endpoint bit)

A written proof (not included) rests on one finite table on a middle circle (facts F4 and F5 there).
The 8 dots of a light on a middle circle sit at the angles 90·j + φ (first square, s = 0) and 90·j − φ
(second square, s = 1), j = 0, 1, 2, 3; φ is the light's angle from the spine in the B's plane.
Index v = 4·s + j for dots and for edges: edge v joins dot v and dot 4·s + (j + 1) mod 4 (a quarter turn).
A *mask* is a set of drawn edges with no full square (225 of the 256 edge sets).
The *ink* of a mask: the set of gaps between neighbouring dots covered by its quarters; the gap that starts at
dot v is covered by edge e exactly when (angle of v − angle of e) mod 360 < 90 (fact F3: it depends only on
the cyclic order of the 8 dots, which is the same inside each class).
The *degrees*: for each dot, the number of drawn edges at it (0, 1 or 2), as base-4 digits.

One whole-degree representative per class: A1 φ = 18 (the upper bend point U is at 18.43°), A2 φ = 72 (the past-bend
point beyond 45° is at 71.57°), A3 φ = −72, A4 φ = −18. That every φ inside a class gives the same table is F3
(by hand; checked by script at every whole degree).

Statements, all by `decide +kernel` (the kernel reduces `decide p` to `true`; no `native_decide`):
- `mask_count`: 225 masks.
- `F4_same_degrees φ`: for one light, equal ink and equal degrees force equal masks.
- `F4_shift_count φ`: exactly 64 ordered pairs (32 pairs) of different masks have equal ink and degrees that
  differ at exactly two dots, by +1 and −1; `F4_shift_opposite φ`: in every such pair the two dots are
  opposite corners of one square.
- `F5 φ ψ` (two lights of different classes): no two different masks with equal ink for both lights have
  equal degrees, or degrees differing at two dots by +1 and −1.
Core Lean, no Mathlib.
-/

namespace BFormation.Table

/-- Angle of dot (or edge start) `v` at the class representative `φ`, in whole degrees, in [0, 360). -/
def ang (φ : Int) (v : Nat) : Int :=
  Int.emod ((90 * ((v % 4 : Nat) : Int)) + (if v < 4 then φ else -φ)) 360

/-- The ink of mask `m`: bit `v` set when the gap starting at dot `v` is covered by a drawn quarter. -/
def ink (φ : Int) (m : Nat) : Nat :=
  (List.range 8).foldl (fun acc v =>
    if (List.range 8).any (fun e => m.testBit e && decide (Int.emod (ang φ v - ang φ e) 360 < 90))
    then acc ||| (1 <<< v) else acc) 0

/-- The dot after dot `v` in its square. -/
def nxt (v : Nat) : Nat := 4 * (v / 4) + (v % 4 + 1) % 4

/-- Degree of dot `v` in mask `m`: the edges `v` and the one before it in its square. -/
def degAt (m v : Nat) : Nat :=
  (List.range 8).countP (fun e => m.testBit e && (e == v || nxt e == v))

/-- Masks: edge sets with no full square. -/
def isMask (m : Nat) : Bool := (m &&& 15 != 15) && (m >>> 4 != 15)

def masks : List Nat := (List.range 256).filter isMask

def sameDeg (a b : Nat) : Bool := (List.range 8).all (fun v => degAt a v == degAt b v)

/-- Degrees differ at exactly two dots, one by +1 and one by −1. -/
def shifted (a b : Nat) : Bool :=
  let d := (List.range 8).filter (fun v => degAt a v != degAt b v)
  d.length == 2 &&
    d.all (fun v => degAt a v + 1 == degAt b v || degAt b v + 1 == degAt a v) &&
    (d.filter (fun v => degAt a v < degAt b v)).length == 1

/-- The two dots where the degrees differ are opposite corners of one square. -/
def opposite (a b : Nat) : Bool :=
  match (List.range 8).filter (fun v => degAt a v != degAt b v) with
  | [u, w] => u / 4 == w / 4 && (w % 4 + 4 - u % 4) % 4 == 2
  | _ => false

theorem mask_count : masks.length = 225 := by decide +kernel

/-- The ordered end-shift pairs for one light at `φ`: different masks, equal ink, degrees shifted at two dots. -/
def shiftPairs (φ : Int) : List (Nat × Nat) :=
  masks.flatMap (fun a => (masks.filter (fun b => a != b && ink φ a == ink φ b && shifted a b)).map (fun b => (a, b)))

/-- F4 for class A1: equal ink and equal degrees force equal masks. -/
theorem F4_same_degrees_A1 :
    ∀ a ∈ masks, ∀ b ∈ masks, ink 18 a = ink 18 b → sameDeg a b = true → a = b := by decide +kernel

/-- F4 for class A1: exactly 64 ordered (32 unordered) end-shift pairs. -/
theorem F4_shift_count_A1 : (shiftPairs 18).length = 64 := by decide +kernel

/-- F4 for class A1: in every end-shift pair the two dots are opposite corners of one square. -/
theorem F4_shift_opposite_A1 :
    ∀ a ∈ masks, ∀ b ∈ masks, a ≠ b → ink 18 a = ink 18 b → shifted a b = true → opposite a b = true := by
  decide +kernel

/-- F4 for class A2: equal ink and equal degrees force equal masks. -/
theorem F4_same_degrees_A2 :
    ∀ a ∈ masks, ∀ b ∈ masks, ink 72 a = ink 72 b → sameDeg a b = true → a = b := by decide +kernel

/-- F4 for class A2: exactly 64 ordered (32 unordered) end-shift pairs. -/
theorem F4_shift_count_A2 : (shiftPairs 72).length = 64 := by decide +kernel

/-- F4 for class A2: in every end-shift pair the two dots are opposite corners of one square. -/
theorem F4_shift_opposite_A2 :
    ∀ a ∈ masks, ∀ b ∈ masks, a ≠ b → ink 72 a = ink 72 b → shifted a b = true → opposite a b = true := by
  decide +kernel

/-- F4 for class A3: equal ink and equal degrees force equal masks. -/
theorem F4_same_degrees_A3 :
    ∀ a ∈ masks, ∀ b ∈ masks, ink (-72) a = ink (-72) b → sameDeg a b = true → a = b := by decide +kernel

/-- F4 for class A3: exactly 64 ordered (32 unordered) end-shift pairs. -/
theorem F4_shift_count_A3 : (shiftPairs (-72)).length = 64 := by decide +kernel

/-- F4 for class A3: in every end-shift pair the two dots are opposite corners of one square. -/
theorem F4_shift_opposite_A3 :
    ∀ a ∈ masks, ∀ b ∈ masks, a ≠ b → ink (-72) a = ink (-72) b → shifted a b = true → opposite a b = true := by
  decide +kernel

/-- F4 for class A4: equal ink and equal degrees force equal masks. -/
theorem F4_same_degrees_A4 :
    ∀ a ∈ masks, ∀ b ∈ masks, ink (-18) a = ink (-18) b → sameDeg a b = true → a = b := by decide +kernel

/-- F4 for class A4: exactly 64 ordered (32 unordered) end-shift pairs. -/
theorem F4_shift_count_A4 : (shiftPairs (-18)).length = 64 := by decide +kernel

/-- F4 for class A4: in every end-shift pair the two dots are opposite corners of one square. -/
theorem F4_shift_opposite_A4 :
    ∀ a ∈ masks, ∀ b ∈ masks, a ≠ b → ink (-18) a = ink (-18) b → shifted a b = true → opposite a b = true := by
  decide +kernel

/-- F5 for classes A1 and A2: no pair of different masks with equal ink for both lights has equal or
shifted degrees. -/
theorem F5_A1_A2 :
    ∀ a ∈ masks, ∀ b ∈ masks, a ≠ b → ink 18 a = ink 18 b → ink 72 a = ink 72 b →
      sameDeg a b = false ∧ shifted a b = false := by decide +kernel

/-- F5 for classes A1 and A3: no pair of different masks with equal ink for both lights has equal or
shifted degrees. -/
theorem F5_A1_A3 :
    ∀ a ∈ masks, ∀ b ∈ masks, a ≠ b → ink 18 a = ink 18 b → ink (-72) a = ink (-72) b →
      sameDeg a b = false ∧ shifted a b = false := by decide +kernel

/-- F5 for classes A1 and A4: no pair of different masks with equal ink for both lights has equal or
shifted degrees. -/
theorem F5_A1_A4 :
    ∀ a ∈ masks, ∀ b ∈ masks, a ≠ b → ink 18 a = ink 18 b → ink (-18) a = ink (-18) b →
      sameDeg a b = false ∧ shifted a b = false := by decide +kernel

/-- F5 for classes A2 and A3: no pair of different masks with equal ink for both lights has equal or
shifted degrees. -/
theorem F5_A2_A3 :
    ∀ a ∈ masks, ∀ b ∈ masks, a ≠ b → ink 72 a = ink 72 b → ink (-72) a = ink (-72) b →
      sameDeg a b = false ∧ shifted a b = false := by decide +kernel

/-- F5 for classes A2 and A4: no pair of different masks with equal ink for both lights has equal or
shifted degrees. -/
theorem F5_A2_A4 :
    ∀ a ∈ masks, ∀ b ∈ masks, a ≠ b → ink 72 a = ink 72 b → ink (-18) a = ink (-18) b →
      sameDeg a b = false ∧ shifted a b = false := by decide +kernel

/-- F5 for classes A3 and A4: no pair of different masks with equal ink for both lights has equal or
shifted degrees. -/
theorem F5_A3_A4 :
    ∀ a ∈ masks, ∀ b ∈ masks, a ≠ b → ink (-72) a = ink (-72) b → ink (-18) a = ink (-18) b →
      sameDeg a b = false ∧ shifted a b = false := by decide +kernel

end BFormation.Table
