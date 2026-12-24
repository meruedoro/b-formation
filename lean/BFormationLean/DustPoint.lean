import Mathlib
import BFormationLean.DustPiece

/-!
# Dust at r = 1/5: every connected piece is a point (C2b)

The B set at r = 1/5 is the piece of depth 0 at the origin (`Bset`): all points Σ_{j ≥ 0} 5^-(j+1) · t j over
tails t of bend points.
- `tail_shift`, `piece_split`, `bset_cover`: at every depth k the B set is covered by the pieces of depth k (the
  first bend point of a tail moves into the position, the rest stays a tail).
- `connected_close`: a connected subset C of the B set lies in one linked group at every depth. Split the depth-k
  pieces into those linked to a's piece and the rest: both unions are closed, they share no point (pieces that
  meet are linked, `piece_meet`), and together they cover C, so C lies in the first. By `group_close` any two
  points of C are within 11/2 · 5^-k along each axis.
- `connected_point`, `bset_totally_disconnected`: letting k grow, any two points of C are equal. Every connected
  piece of the B set is a single point: the B set at 1/5 is dust.
-/

namespace BFormation.DustK

/-- The B set at r = 1/5. -/
noncomputable def Bset : Set (Fin 3 → ℝ) := piece 0 ((0, 0, 0) : V)

/-- The first bend point of a tail, and the rest. -/
theorem tail_shift (t : ℕ → V) (ht : t ∈ Tails) (i : Fin 3) :
    tailPt t i = 1 / 5 * (coord (t 0) i.val : ℝ) + 1 / 5 * tailPt (fun j => t (j + 1)) i := by
  have ht' : ∀ j, t j ∈ digits := ht
  obtain ⟨hs, -, -⟩ := tail_bound t i.val ht' i.isLt
  unfold tailPt
  rw [hs.tsum_eq_zero_add, ← tsum_mul_left]
  have h0 : w 0 = 1 / 5 := by unfold w; norm_num
  rw [h0]
  congr 1
  refine tsum_congr (fun j => ?_)
  change w (j + 1) * (coord (t (j + 1)) i.val : ℝ) = 1 / 5 * (w j * (coord (t (j + 1)) i.val : ℝ))
  unfold w
  ring

/-- Every point of a piece lies in one of its 24 children. -/
theorem piece_split (k : ℕ) (m : V) (x : Fin 3 → ℝ) (hx : x ∈ piece k m) :
    ∃ q ∈ digits, x ∈ piece (k + 1) (add (five m) q) := by
  obtain ⟨t, ht, rfl⟩ := hx
  have ht' : ∀ j, t j ∈ digits := ht
  refine ⟨t 0, ht' 0, fun j => t (j + 1),
    (show ∀ j, (fun j => t (j + 1)) j ∈ digits from fun j => ht' (j + 1)), ?_⟩
  funext i
  change (1 / 5 : ℝ) ^ (k + 1) * ((coord (add (five m) (t 0)) i.val : ℝ) + tailPt (fun j => t (j + 1)) i) =
    (1 / 5 : ℝ) ^ k * ((coord m i.val : ℝ) + tailPt t i)
  rw [tail_shift t ht i, coord_add, coord_five]
  push_cast
  ring

/-- At every depth the pieces of that depth cover the B set. -/
theorem bset_cover : ∀ k, ∀ x ∈ Bset, ∃ m ∈ pos k, x ∈ piece k m := by
  intro k
  induction k with
  | zero => intro x hx; exact ⟨(0, 0, 0), by decide, hx⟩
  | succ k ih =>
    intro x hx
    obtain ⟨m, hm, hxm⟩ := ih x hx
    obtain ⟨q, hq, hxq⟩ := piece_split k m x hxm
    exact ⟨add (five m) q, mem_children.2 ⟨m, hm, q, hq, rfl⟩, hxq⟩

/-- The union of the depth-k pieces whose positions satisfy R. -/
noncomputable def unionOf (k : ℕ) (R : V → Prop) : Set (Fin 3 → ℝ) := ⋃ y ∈ {y : V | y ∈ pos k ∧ R y}, piece k y

theorem mem_unionOf {k : ℕ} {R : V → Prop} {p : Fin 3 → ℝ} :
    p ∈ unionOf k R ↔ ∃ y, (y ∈ pos k ∧ R y) ∧ p ∈ piece k y := by
  unfold unionOf
  rw [Set.mem_iUnion₂]
  constructor
  · rintro ⟨y, hy, hp⟩
    exact ⟨y, hy, hp⟩
  · rintro ⟨y, hy, hp⟩
    exact ⟨y, hy, hp⟩

/-- Finitely many closed pieces: the union is closed. -/
theorem unionOf_closed (k : ℕ) (R : V → Prop) : IsClosed (unionOf k R) := by
  unfold unionOf
  exact ((List.finite_toSet (pos k)).subset (fun y (hy : y ∈ {y : V | y ∈ pos k ∧ R y}) => hy.1)).isClosed_biUnion
    (fun y _ => piece_closed k y)

/-- A connected subset of the B set lies in one linked group at every depth, so any two of its points are within
11/2 · 5^-k along each axis. -/
theorem connected_close (C : Set (Fin 3 → ℝ)) (hCK : C ⊆ Bset) (hC : IsPreconnected C)
    (a : Fin 3 → ℝ) (ha : a ∈ C) (b : Fin 3 → ℝ) (hb : b ∈ C) (k : ℕ) (i : Fin 3) :
    |a i - b i| ≤ 11 / 2 * (1 / 5 : ℝ) ^ k := by
  obtain ⟨x, hx, hax⟩ := bset_cover k a (hCK ha)
  have hcov : C ⊆ unionOf k (Reach k x) ∪ unionOf k (fun y => ¬ Reach k x y) := by
    intro p hp
    obtain ⟨y, hy, hpy⟩ := bset_cover k p (hCK hp)
    by_cases hr : Reach k x y
    · exact Or.inl (mem_unionOf.2 ⟨y, ⟨hy, hr⟩, hpy⟩)
    · exact Or.inr (mem_unionOf.2 ⟨y, ⟨hy, hr⟩, hpy⟩)
  have hdis : C ∩ (unionOf k (Reach k x) ∩ unionOf k (fun y => ¬ Reach k x y)) = ∅ := by
    ext p
    constructor
    · rintro ⟨_, hpU, hpW⟩
      obtain ⟨y, ⟨hy, hry⟩, hpy⟩ := mem_unionOf.1 hpU
      obtain ⟨z, ⟨hz, hrz⟩, hpz⟩ := mem_unionOf.1 hpW
      have hne : y ≠ z := by
        rintro rfl
        exact hrz hry
      obtain ⟨l, hl, hzl⟩ :=
        (piece_meet k y z (pos_even k y hy) (pos_even k z hz) hne).1 ⟨p, hpy, hpz⟩
      rw [hzl] at hz hrz
      exact (hrz (Reach.step hry hl hz)).elim
    · intro h
      exact (h : False).elim
  have haU : a ∈ unionOf k (Reach k x) := mem_unionOf.2 ⟨x, ⟨hx, Reach.refl⟩, hax⟩
  rcases isPreconnected_iff_subset_of_disjoint_closed.1 hC _ _ (unionOf_closed k _) (unionOf_closed k _)
      hcov hdis with hCU | hCW
  · obtain ⟨z, ⟨_, hrz⟩, hbz⟩ := mem_unionOf.1 (hCU hb)
    exact group_close k x hx x z Reach.refl hrz a b hax hbz i
  · have h : a ∈ C ∩ (unionOf k (Reach k x) ∩ unionOf k (fun y => ¬ Reach k x y)) := ⟨ha, haU, hCW ha⟩
    rw [hdis] at h
    exact (h : False).elim

/-- Points that are within 11/2 · 5^-k along each axis at every depth k are equal. -/
theorem eq_of_close (a b : Fin 3 → ℝ) (h : ∀ k : ℕ, ∀ i, |a i - b i| ≤ 11 / 2 * (1 / 5 : ℝ) ^ k) : a = b := by
  funext i
  by_contra hne
  have hd : 0 < |a i - b i| := abs_pos.2 (sub_ne_zero.2 hne)
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (mul_pos hd (by norm_num : (0 : ℝ) < 2 / 11))
    (by norm_num : (1 / 5 : ℝ) < 1)
  have hk' := h k i
  linarith

/-- **Every connected piece of the B set is a single point.** -/
theorem connected_point (C : Set (Fin 3 → ℝ)) (hCK : C ⊆ Bset) (hC : IsPreconnected C) :
    ∀ a ∈ C, ∀ b ∈ C, a = b :=
  fun a ha b hb => eq_of_close a b (fun k i => connected_close C hCK hC a ha b hb k i)

/-- The B set at r = 1/5 is totally disconnected: it is dust. -/
theorem bset_totally_disconnected : IsTotallyDisconnected Bset :=
  fun C hCK hC => connected_point C hCK hC

end BFormation.DustK
