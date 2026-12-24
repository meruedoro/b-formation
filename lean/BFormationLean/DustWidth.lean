import BFormationLean.DustTheorem

/-!
# Dust at r = 1/5: the width of a linked group

`group_width`: at every depth k, two pieces in the same group (joined to one piece by chains of links) differ by
at most 4 in every coordinate of their positions. Pieces of depth k sit 5^-k apart, so a linked group of depth k
is at most 4·5^-k wide along each axis, plus the size of one piece (C2a, measurement half; the real-number half is
`DustPiece.lean`).

Proof: by the invariant of `DustTheorem`, the group lies in one turned and shifted copy of one of the four
shapes. A good turn changes each coordinate only by a sign (`good_sign`), and every shape spans at most 4 along
each axis (`reps_spread`, checked by the kernel).
-/

namespace BFormation.DustK

/-- Every shape spans at most 4 along each axis. -/
theorem reps_spread : ∀ s ≤ 3, ∀ a ∈ reps.getD s [], ∀ b ∈ reps.getD s [], ∀ j < 3,
    coord a j - coord b j ≤ 4 ∧ coord b j - coord a j ≤ 4 := by decide

/-- Places 2 and above all read the third coordinate. -/
theorem coord_high (v : V) (j : Nat) (hj : 2 ≤ j) : coord v j = coord v 2 := by
  match j, hj with
  | n + 2, _ => rfl

theorem reps_spread' (s : Nat) (hs : s ≤ 3) (a b : V) (ha : a ∈ reps.getD s []) (hb : b ∈ reps.getD s [])
    (j : Nat) : coord a j - coord b j ≤ 4 ∧ coord b j - coord a j ≤ 4 := by
  by_cases hj : j < 3
  · exact reps_spread s hs a ha b hb j hj
  · rw [coord_high a j (by omega), coord_high b j (by omega)]
    exact reps_spread s hs a ha b hb 2 (by decide)

/-- Bend points with a 3 in each place (places 2 and above read the third coordinate). -/
theorem digit_three : ∀ j < 3, ∃ q ∈ digits, coord q j = 3 := by decide

theorem digit_coord_le : ∀ q ∈ digits, ∀ j < 3, coord q j ≤ 3 ∧ -3 ≤ coord q j := by decide

/-- A good turn changes each coordinate only by a sign. -/
theorem good_sign {e : Sym} (he : Good e) (k : Nat) (hk : k < 3) : sAt e k = 1 ∨ sAt e k = -1 := by
  obtain ⟨_, hd, ho, _⟩ := he
  -- a bend point with a 3 in the place that e moves to place k
  have hp : ∃ q ∈ digits, coord q (pAt e k) = 3 := by
    by_cases h : pAt e k < 3
    · exact digit_three _ h
    · obtain ⟨q, hq, h3⟩ := digit_three 2 (by decide)
      exact ⟨q, hq, by rw [coord_high q _ (by omega)]; exact h3⟩
  obtain ⟨q, hq, h3⟩ := hp
  have hb := digit_coord_le _ (hd q hq) k hk
  rw [coord_symE, h3] at hb
  -- a bend point with a 3 in place k is reached from some bend point
  obtain ⟨q', hq', h3'⟩ := digit_three k hk
  obtain ⟨q₀, _, hq₀⟩ := ho q' hq'
  have hz : sAt e k * coord q₀ (pAt e k) = 3 := by
    rw [← coord_symE, hq₀]; exact h3'
  have hne : sAt e k ≠ 0 := by
    intro h0; rw [h0] at hz; omega
  omega

/-- **Width of a linked group.** At every depth, two pieces joined to the same piece by chains of links differ by
at most 4 in every coordinate. -/
theorem group_width : ∀ k, ∀ x ∈ pos k, ∀ y z, Reach k x y → Reach k x z →
    ∀ i < 3, coord y i - coord z i ≤ 4 ∧ coord z i - coord y i ≤ 4 := by
  intro k x hx y z hy hz i hi
  obtain ⟨s, hs, e, he, t, hxG, _, hGcl⟩ := inv_all k x hx
  have hin : ∀ w, Reach k x w → w ∈ copy e t (reps.getD s []) := by
    intro w hw
    induction hw with
    | refl => exact hxG
    | step _ hl hyl ih => exact hGcl _ ih _ hl hyl
  obtain ⟨a, ha, rfl⟩ := mem_copy.1 (hin y hy)
  obtain ⟨b, hb, rfl⟩ := mem_copy.1 (hin z hz)
  rw [coord_add, coord_add, coord_symE, coord_symE]
  have hsp := reps_spread' s hs a b ha hb (pAt e i)
  rcases good_sign he i hi with h | h <;> rw [h] <;> omega

end BFormation.DustK
