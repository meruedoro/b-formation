import Mathlib
import BFormationLean.DustMeet
import BFormationLean.DustWidth

/-!
# Dust at r = 1/5: pieces as sets of points (C2a, real-number half)

The piece of depth k at position m is the set of points 5^-k · (m + Σ_{j ≥ 0} 5^-(j+1) · t j) over all tails t of
bend points (`piece`).
- `piece_box`: every point of the piece lies within 3/4 · 5^-k of 5^-k · m along each axis.
- `piece_compact`, `piece_closed`: the piece is compact, hence closed (the tails form a compact product of finite
  sets, and the point depends continuously on the tail).
- `piece_meet`: two different pieces of depth k (even-sum positions) share a point exactly when their positions
  differ by a link (`meet_iff_link`, scaled).
- `group_close`: points of pieces in one linked group (`Reach`) lie within 11/2 · 5^-k of each other along each
  axis (`group_width` plus two boxes).
C2b (a connected set lies in one group, so it is a point) builds on these.
-/

namespace BFormation.DustK

/-- Coordinate i of the tail point Σ 5^-(j+1) · t j. -/
noncomputable def tailPt (t : ℕ → V) (i : Fin 3) : ℝ := ∑' j, w j * (coord (t j) i.val : ℝ)

/-- Tails of bend points. -/
def Tails : Set (ℕ → V) := {t | ∀ j, t j ∈ digits}

/-- The piece of depth k at position m. -/
noncomputable def piece (k : ℕ) (m : V) : Set (Fin 3 → ℝ) :=
  (fun t i => (1 / 5 : ℝ) ^ k * ((coord m i.val : ℝ) + tailPt t i)) '' Tails

/-- Every point of a piece lies within 3/4 · 5^-k of the scaled position along each axis. -/
theorem piece_box (k : ℕ) (m : V) (x : Fin 3 → ℝ) (hx : x ∈ piece k m) (i : Fin 3) :
    |x i - (1 / 5 : ℝ) ^ k * (coord m i.val : ℝ)| ≤ 3 / 4 * (1 / 5 : ℝ) ^ k := by
  obtain ⟨t, ht, rfl⟩ := hx
  have ht' : ∀ j, t j ∈ digits := ht
  obtain ⟨-, h1, h2⟩ := tail_bound t i.val ht' i.isLt
  have hp : (0 : ℝ) < (1 / 5 : ℝ) ^ k := by positivity
  have hS : |tailPt t i| ≤ 3 / 4 := abs_le.2 ⟨h1, h2⟩
  have e : (1 / 5 : ℝ) ^ k * ((coord m i.val : ℝ) + tailPt t i) - (1 / 5 : ℝ) ^ k * (coord m i.val : ℝ) =
      (1 / 5 : ℝ) ^ k * tailPt t i := by ring
  show |(1 / 5 : ℝ) ^ k * ((coord m i.val : ℝ) + tailPt t i) - (1 / 5 : ℝ) ^ k * (coord m i.val : ℝ)| ≤
    3 / 4 * (1 / 5 : ℝ) ^ k
  rw [e, abs_mul, abs_of_pos hp, mul_comm]
  exact mul_le_mul_of_nonneg_right hS hp.le

/-- The tails form a compact set: a product of finite sets. -/
theorem tails_compact : IsCompact Tails := by
  have h : Tails = Set.pi Set.univ (fun _ : ℕ => {q : V | q ∈ digits}) := by
    ext t
    simp [Tails, Set.mem_pi]
  rw [h]
  exact isCompact_univ_pi (fun _ => (List.finite_toSet digits).isCompact)

/-- The tail point depends continuously on the tail. -/
theorem tail_cont (i : Fin 3) : ContinuousOn (fun t : ℕ → V => tailPt t i) Tails := by
  unfold tailPt
  refine continuousOn_tsum (f := fun j (t : ℕ → V) => w j * (coord (t j) i.val : ℝ))
    (u := fun j => 3 * w j) (fun j => ?_) (w_summable.mul_left 3) ?_
  · exact ((continuous_of_discreteTopology (f := fun v : V => w j * (coord v i.val : ℝ))).comp
      (continuous_apply j)).continuousOn
  · intro j t ht
    have ht' : ∀ j, t j ∈ digits := ht
    have hb := digits_coord_bound (t j) (ht' j) i.val i.isLt
    have hb' : |(coord (t j) i.val : ℝ)| ≤ 3 :=
      abs_le.2 ⟨by exact_mod_cast hb.1, by exact_mod_cast hb.2⟩
    show ‖w j * (coord (t j) i.val : ℝ)‖ ≤ 3 * w j
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (w_nonneg j), mul_comm]
    exact mul_le_mul_of_nonneg_right hb' (w_nonneg j)

/-- Every piece is compact. -/
theorem piece_compact (k : ℕ) (m : V) : IsCompact (piece k m) := by
  unfold piece
  refine tails_compact.image_of_continuousOn ?_
  refine continuousOn_pi.2 (fun i => ?_)
  show ContinuousOn (fun t : ℕ → V => (1 / 5 : ℝ) ^ k * ((coord m i.val : ℝ) + tailPt t i)) Tails
  exact continuousOn_const.mul (continuousOn_const.add (tail_cont i))

/-- Every piece is closed. -/
theorem piece_closed (k : ℕ) (m : V) : IsClosed (piece k m) := (piece_compact k m).isClosed

/-- Two different pieces of depth k share a point exactly when their positions differ by a link. -/
theorem piece_meet (k : ℕ) (m n : V) (hm : evenSum m) (hn : evenSum n) (hne : m ≠ n) :
    (piece k m ∩ piece k n).Nonempty ↔ ∃ l ∈ links, n = add m l := by
  have hp : (0 : ℝ) < (1 / 5 : ℝ) ^ k := by positivity
  rw [← meet_iff_link m n hm hn hne]
  constructor
  · rintro ⟨x, ⟨s, hs, hsx⟩, ⟨t, ht, htx⟩⟩
    refine ⟨s, t, hs, ht, fun i hi => ?_⟩
    have h1 : (1 / 5 : ℝ) ^ k * ((coord m i : ℝ) + tailPt s ⟨i, hi⟩) = x ⟨i, hi⟩ := congrFun hsx ⟨i, hi⟩
    have h2 : (1 / 5 : ℝ) ^ k * ((coord n i : ℝ) + tailPt t ⟨i, hi⟩) = x ⟨i, hi⟩ := congrFun htx ⟨i, hi⟩
    exact mul_left_cancel₀ hp.ne' (h1.trans h2.symm)
  · rintro ⟨s, t, hs, ht, heq⟩
    refine ⟨fun i => (1 / 5 : ℝ) ^ k * ((coord m i.val : ℝ) + tailPt s i), ⟨s, hs, rfl⟩, ⟨t, ht, ?_⟩⟩
    funext i
    have h := heq i.val i.isLt
    unfold limitPt at h
    show (1 / 5 : ℝ) ^ k * ((coord n i.val : ℝ) + tailPt t i) =
      (1 / 5 : ℝ) ^ k * ((coord m i.val : ℝ) + tailPt s i)
    unfold tailPt
    rw [h]

/-- Points of pieces in one linked group lie within 11/2 · 5^-k of each other along each axis. -/
theorem group_close (k : ℕ) (x : V) (hx : x ∈ pos k) (y z : V) (hy : Reach k x y) (hz : Reach k x z)
    (a b : Fin 3 → ℝ) (ha : a ∈ piece k y) (hb : b ∈ piece k z) (i : Fin 3) :
    |a i - b i| ≤ 11 / 2 * (1 / 5 : ℝ) ^ k := by
  have h1 := piece_box k y a ha i
  have h2 := piece_box k z b hb i
  obtain ⟨g1, g2⟩ := group_width k x hx y z hy hz i.val i.isLt
  have g1' : (coord y i.val : ℝ) - (coord z i.val : ℝ) ≤ 4 := by exact_mod_cast g1
  have g2' : (coord z i.val : ℝ) - (coord y i.val : ℝ) ≤ 4 := by exact_mod_cast g2
  have hp : (0 : ℝ) < (1 / 5 : ℝ) ^ k := by positivity
  have c1 := mul_le_mul_of_nonneg_left g1' hp.le
  have c2 := mul_le_mul_of_nonneg_left g2' hp.le
  rw [abs_le] at h1 h2 ⊢
  constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2, c1, c2]

end BFormation.DustK
