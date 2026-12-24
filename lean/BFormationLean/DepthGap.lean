import Mathlib
import BFormationLean.RingGap

/-!
# The ring gap at finite depth (B formation)

Doubled coordinates, as in `RingGap`: a point of the world of `a`, followed for k levels by the digits `s`, is
`pt r a s = P a + Σ_j r^(j+1) · P (s j)`. Let `S = Σ_{j<k} r^(j+1)` and `d = P b − P a` for ring neighbours a, b.

- `depth_lower`: for every r ≥ 0, every depth and all digits, the two worlds are separated along d by at least
  2·(1 − 4S).
- `depth_attained`: for every r and every depth there are digits (constant tails) for which the difference of
  the two points is exactly (1 − 4S)·d, i.e. parallel to d.
- `depth_nonneg`: for 0 ≤ r ≤ 1/5, 1 − 4S ≥ 0.

Together (Cauchy–Schwarz, |d| = √2): the closest two points are exactly (1 − 4S)·√2 apart in doubled units, i.e.
(1 − 5r + 4r^(k+1)) / (√2 (1 − r)) in ordinary units with k + 1 digits in total. The Cauchy–Schwarz step and the
closed form of S are left to the text.
-/

namespace BFormation

open Finset

/-- Every pair of ring neighbours has a continuing tail pair: P u − P v = 4 (P b − P a). -/
theorem tails_exist : ∀ a b : Fin 24, ringPair a b →
    ∃ u v : Fin 24, ∀ i : Fin 3, P u i - P v i = 4 * (P b i - P a i) := by
  decide

/-- d · d = 2 for ring neighbours. -/
theorem ring_dd (a b : Fin 24) (hab : ringPair a b) :
    ∑ i : Fin 3, ((P b i - P a i : ℤ) : ℝ) * ((P b i : ℝ) - P a i) = 2 := by
  have h := hab
  unfold ringPair sqd at h
  have : (∑ i : Fin 3, ((P b i - P a i) ^ 2 : ℤ) : ℝ) = 2 := by exact_mod_cast h
  rw [← this]
  push_cast
  refine Finset.sum_congr rfl (fun i _ => by ring)

/-- Each digit changes the separation along d by at least −8. -/
theorem digit_step (a b : Fin 24) (hab : ringPair a b) (x y : Fin 24) :
    (-8 : ℝ) ≤ ∑ i : Fin 3, ((P b i - P a i : ℤ) : ℝ) * ((P y i : ℝ) - P x i) := by
  have h1' := ring_spread a b hab y
  have h2' := ring_spread a b hab x
  have e1 : (∑ i : Fin 3, ((P b i - P a i) * P y i : ℤ) : ℝ) ≥ -4 := by
    have := (abs_le.mp h1').1; exact_mod_cast this
  have e2 : (∑ i : Fin 3, ((P b i - P a i) * P x i : ℤ) : ℝ) ≤ 4 := by
    have := (abs_le.mp h2').2; exact_mod_cast this
  push_cast at e1 e2
  have : ∑ i : Fin 3, ((P b i - P a i : ℤ) : ℝ) * ((P y i : ℝ) - P x i) =
      ∑ i : Fin 3, ((P b i : ℝ) - P a i) * P y i - ∑ i : Fin 3, ((P b i : ℝ) - P a i) * P x i := by
    rw [← Finset.sum_sub_distrib]; push_cast; refine Finset.sum_congr rfl (fun i _ => by ring)
  rw [this]; linarith

/-- The separation along d, digit by digit. -/
theorem sep_expand (a b : Fin 24) (hab : ringPair a b) (r : ℝ) {k : ℕ} (s t : Fin k → Fin 24) :
    ∑ i : Fin 3, ((P b i - P a i : ℤ) : ℝ) * (pt r b t i - pt r a s i) =
      2 + ∑ j : Fin k, r ^ (j.val + 1) *
        ∑ i : Fin 3, ((P b i - P a i : ℤ) : ℝ) * ((P (t j) i : ℝ) - P (s j) i) := by
  rw [← ring_dd a b hab]
  simp only [pt]
  have e : ∀ i : Fin 3, ((P b i - P a i : ℤ) : ℝ) *
      ((P b i : ℝ) + ∑ j : Fin k, r ^ (j.val + 1) * (P (t j) i : ℝ) -
        ((P a i : ℝ) + ∑ j : Fin k, r ^ (j.val + 1) * (P (s j) i : ℝ))) =
      ((P b i - P a i : ℤ) : ℝ) * ((P b i : ℝ) - P a i) +
        ∑ j : Fin k, r ^ (j.val + 1) * (((P b i - P a i : ℤ) : ℝ) * ((P (t j) i : ℝ) - P (s j) i)) := by
    intro i
    have hd : ∑ j : Fin k, r ^ (j.val + 1) * (P (t j) i : ℝ) -
        ∑ j : Fin k, r ^ (j.val + 1) * (P (s j) i : ℝ) =
        ∑ j : Fin k, r ^ (j.val + 1) * ((P (t j) i : ℝ) - P (s j) i) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl (fun j _ => by ring)
    calc ((P b i - P a i : ℤ) : ℝ) *
          ((P b i : ℝ) + ∑ j : Fin k, r ^ (j.val + 1) * (P (t j) i : ℝ) -
            ((P a i : ℝ) + ∑ j : Fin k, r ^ (j.val + 1) * (P (s j) i : ℝ)))
        = ((P b i - P a i : ℤ) : ℝ) * ((P b i : ℝ) - P a i) +
            ((P b i - P a i : ℤ) : ℝ) * (∑ j : Fin k, r ^ (j.val + 1) * (P (t j) i : ℝ) -
              ∑ j : Fin k, r ^ (j.val + 1) * (P (s j) i : ℝ)) := by ring
      _ = _ := by
        rw [hd, Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl (fun j _ => by ring)
  rw [Finset.sum_congr rfl (fun i _ => e i), Finset.sum_add_distrib, Finset.sum_comm]
  congr 1
  exact Finset.sum_congr rfl (fun j _ => by rw [Finset.mul_sum])

/-- **Finite depth, lower bound.** Along d the two worlds are at least 2·(1 − 4S) apart. -/
theorem depth_lower (a b : Fin 24) (hab : ringPair a b) (r : ℝ) (h0 : 0 ≤ r) {k : ℕ}
    (s t : Fin k → Fin 24) :
    2 * (1 - 4 * ∑ j : Fin k, r ^ (j.val + 1)) ≤
      ∑ i : Fin 3, ((P b i - P a i : ℤ) : ℝ) * (pt r b t i - pt r a s i) := by
  rw [sep_expand a b hab r s t]
  have hlow : ∑ j : Fin k, r ^ (j.val + 1) * (-8) ≤ ∑ j : Fin k, r ^ (j.val + 1) *
      ∑ i : Fin 3, ((P b i - P a i : ℤ) : ℝ) * ((P (t j) i : ℝ) - P (s j) i) :=
    Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (digit_step a b hab (s j) (t j)) (pow_nonneg h0 _))
  rw [← Finset.sum_mul] at hlow
  linarith

/-- **Finite depth, attained.** Constant tails make the difference exactly (1 − 4S)·d. -/
theorem depth_attained (a b : Fin 24) (hab : ringPair a b) (r : ℝ) (k : ℕ) :
    ∃ s t : Fin k → Fin 24, ∀ i : Fin 3,
      pt r b t i - pt r a s i = (1 - 4 * ∑ j : Fin k, r ^ (j.val + 1)) * ((P b i : ℝ) - P a i) := by
  obtain ⟨u, v, huv⟩ := tails_exist a b hab
  refine ⟨fun _ => u, fun _ => v, fun i => ?_⟩
  have hR : (P u i : ℝ) - P v i = 4 * ((P b i : ℝ) - P a i) := by exact_mod_cast huv i
  simp only [pt]
  have hv : ∑ j : Fin k, r ^ (j.val + 1) * (P v i : ℝ) = (∑ j : Fin k, r ^ (j.val + 1)) * P v i := by
    rw [Finset.sum_mul]
  have hu : ∑ j : Fin k, r ^ (j.val + 1) * (P u i : ℝ) = (∑ j : Fin k, r ^ (j.val + 1)) * P u i := by
    rw [Finset.sum_mul]
  rw [hv, hu]
  have hv' : (P v i : ℝ) = P u i - 4 * ((P b i : ℝ) - P a i) := by linarith
  rw [hv']
  ring

/-- For 0 ≤ r ≤ 1/5 the factor 1 − 4S is not negative, at every depth. -/
theorem depth_nonneg (r : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 1 / 5) (k : ℕ) :
    0 ≤ 1 - 4 * ∑ j : Fin k, r ^ (j.val + 1) := by
  have hpos : 0 < 1 - r := by linarith
  have hgeom : ∑ j : Fin k, r ^ (j.val + 1) ≤ r / (1 - r) := by
    rw [Fin.sum_univ_eq_sum_range (fun j => r ^ (j + 1)) k]
    have : ∑ j ∈ range k, r ^ (j + 1) = r * ∑ j ∈ range k, r ^ j := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun j _ => by ring)
    rw [this, geom_sum_eq (by linarith : r ≠ 1)]
    rw [div_eq_mul_inv, div_eq_mul_inv]
    have hk : 0 ≤ r ^ k := pow_nonneg h0 k
    have : (r ^ k - 1) * (r - 1)⁻¹ ≤ (1 - r)⁻¹ := by
      rw [show (r ^ k - 1) * (r - 1)⁻¹ = (1 - r ^ k) * (1 - r)⁻¹ by
        rw [show r - 1 = -(1 - r) by ring, inv_neg]; ring]
      have := inv_pos.mpr hpos
      nlinarith
    exact mul_le_mul_of_nonneg_left this h0
  have hq : r / (1 - r) ≤ 1 / 4 := by
    rw [div_le_iff₀ hpos]; linarith
  linarith

end BFormation
