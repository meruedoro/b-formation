import BFormationLean.DustKernel

/-!
# The colour rule for contacts (suggested by GPT)

Doubled bend points are the signed permutations of (3, 1, 0). Colour each by the parity of the order of its
absolute values (`colour`). Then:
- every quarter turn flips the colour (`colour_flip`);
- the two tail points of every contact (u = v + 4l, l a link) have opposite colours (`tails_opposite`);
- so a walk of quarter turns between them has odd length (`walk_odd`);
- if the worlds of a level are joined one after the other (G), that walk has 23·D + b − a steps, where D is the
  gap of the two prefixes and a, b the next digits. Hence D and the next gap 24·D + b − a have opposite
  parity (`gap_parity`): the gaps alternate odd, even, odd, … This is what keeps the clock gap of a contact
  above 3 + 1/575 units in a growth joined at every level.
-/

namespace BFormation.DustK

/-- The six quarter turns of a position: about x, y and z, each way. -/
def qturns (p : V) : List V :=
  [(p.1, -p.2.2, p.2.1), (p.2.2, p.2.1, -p.1), (-p.2.1, p.1, p.2.2),
   (p.1, p.2.2, -p.2.1), (-p.2.2, p.2.1, p.1), (p.2.1, -p.1, p.2.2)]

/-- Colour: parity of the number of out-of-order pairs among the absolute coordinates. -/
def colour (p : V) : Bool :=
  let x := p.1.natAbs
  let y := p.2.1.natAbs
  let z := p.2.2.natAbs
  ((if x > y then 1 else 0) + (if x > z then 1 else 0) + (if y > z then 1 else 0)) % 2 == 1

theorem qturns_digits' : ∀ p ∈ digits, ∀ q ∈ qturns p, ∃ q' ∈ digits, q = q' := by decide

theorem qturns_digits (p : V) (hp : p ∈ digits) (q : V) (hq : q ∈ qturns p) : q ∈ digits := by
  obtain ⟨q', hq', rfl⟩ := qturns_digits' p hp q hq
  exact hq'

theorem colour_flip : ∀ p ∈ digits, ∀ q ∈ qturns p, colour q ≠ colour p := by decide

/-- Four times a link. -/
def four (l : V) : V := (4 * l.1, 4 * l.2.1, 4 * l.2.2)

theorem tails_opposite : ∀ l ∈ links, ∀ u ∈ digits, ∀ v ∈ digits, u = add v (four l) → colour u ≠ colour v := by
  decide

/-- A walk of `n` quarter turns from `p` to `r` through bend points. -/
inductive Walk : V → V → Nat → Prop
  | nil (p : V) : Walk p p 0
  | cons {p q r : V} {n : Nat} : p ∈ digits → q ∈ qturns p → Walk q r n → Walk p r (n + 1)

/-- Along a walk the colour flips at every step. -/
theorem walk_colour {p r : V} {n : Nat} (h : Walk p r n) : colour r = (colour p ^^ (n % 2 == 1)) := by
  induction h with
  | nil p => simp
  | @cons p q r n hp hq _ ih =>
    have hf := colour_flip p hp q hq
    have hq' : colour q = !colour p := by
      cases hcq : colour q <;> cases hcp : colour p <;> simp_all
    rw [ih, hq']
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · have h2 : (n + 1) % 2 = 1 := by omega
      rw [h, h2]; cases colour p <;> rfl
    · have h2 : (n + 1) % 2 = 0 := by omega
      rw [h, h2]; cases colour p <;> rfl

/-- A walk between points of opposite colour has odd length. -/
theorem walk_odd {u v : V} {n : Nat} (h : Walk u v n) (hc : colour u ≠ colour v) : n % 2 = 1 := by
  have hw := walk_colour h
  rcases Nat.mod_two_eq_zero_or_one n with h0 | h0
  · exfalso
    rw [h0] at hw
    apply hc
    rw [hw]
    simp
  · exact h0

/-- The gap rule: if the walk through all worlds between the two prefixes has 23·D + b − a steps and that number
is odd, then D and the next gap 24·D + b − a have opposite parity. -/
theorem gap_parity (D a b : Int) (n : Nat) (hn : (n : Int) = 23 * D + b - a) (hodd : n % 2 = 1) :
    (D + (24 * D + b - a)) % 2 = 1 := by
  omega

/-- Together: a contact tail pair joined by such a walk forces the gaps to alternate. -/
theorem contact_gap_parity {u v : V} (l : V) (hl : l ∈ links) (hu : u ∈ digits) (hv : v ∈ digits)
    (huv : u = add v (four l)) {n : Nat} (hw : Walk u v n) (D a b : Int) (hn : (n : Int) = 23 * D + b - a) :
    (D + (24 * D + b - a)) % 2 = 1 :=
  gap_parity D a b n hn (walk_odd hw (tails_opposite l hl u hu v hv huv))

end BFormation.DustK
