import Mathlib
import BFormationLean.AxisMod3

/-!
# The ring gap below 1/5 (B formation)

Doubled coordinates: the 24 bend points are `P j` (signed permutations of (3, 1, 0)). Two bend points
are *ring neighbours* when their squared distance is 2 (in ordinary units √(1/2)): same spine, bulge a
quarter turn apart. A point of the world of a, followed for k levels by the digits s, is
`pt r a s = P a + Σ_j r^(j+1) · P (s j)`.

Checked here: for ring neighbours a, b and every 0 ≤ r ≤ 1/5, every depth k and all digit choices
s, t, the two worlds are separated along the direction d = P b − P a by at least
2 (1 − 5r)/(1 − r):  d · (pt r b t − pt r a s) ≥ 2 (1 − 5r)/(1 − r).
Since |d| = √2 (doubled units), this is the lower bound of the ring gap (1 − 5r)/(√2 (1 − r)) in
ordinary units; constant tails show it is exact. Also: there are 48 ordered ring pairs,
and every other pair of distinct bend points has squared distance at least 4 (ordinary distance ≥ 1).
-/

namespace BFormation

open Finset

/-- Squared distance between two doubled bend points. -/
def sqd (a b : Fin 24) : ℤ := ∑ i : Fin 3, (P b i - P a i) ^ 2

/-- Ring neighbours: squared distance 2 in doubled units. -/
def ringPair (a b : Fin 24) : Prop := sqd a b = 2

instance : DecidableRel ringPair := fun a b => inferInstanceAs (Decidable (sqd a b = 2))

/-- There are 48 ordered ring pairs (each point has exactly 2 ring neighbours). -/
theorem ringPair_count : (univ.filter (fun ab : Fin 24 × Fin 24 => ringPair ab.1 ab.2)).card = 48 := by
  decide

/-- Every other pair of distinct bend points is at least 1 apart (squared distance ≥ 4, doubled). -/
theorem others_far : ∀ a b : Fin 24, a ≠ b → ¬ ringPair a b → 4 ≤ sqd a b := by
  decide

/-- Along d = P b − P a every bend point has |d · P j| ≤ 4. -/
theorem ring_spread : ∀ a b : Fin 24, ringPair a b → ∀ j : Fin 24,
    |∑ i : Fin 3, (P b i - P a i) * P j i| ≤ 4 := by
  decide

/-- A point of the world of `a`, followed for k levels by the digits `s` (doubled coordinates). -/
def pt (r : ℝ) (a : Fin 24) {k : ℕ} (s : Fin k → Fin 24) (i : Fin 3) : ℝ :=
  (P a i : ℝ) + ∑ j : Fin k, r ^ (j.val + 1) * (P (s j) i : ℝ)

/-- **Ring gap, lower bound.** For ring neighbours, every 0 ≤ r ≤ 1/5, every depth and all digits,
the two worlds are separated along d = P b − P a by at least 2 (1 − 5r)/(1 − r). -/
theorem ring_gap_lower (a b : Fin 24) (hab : ringPair a b) (r : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 1 / 5)
    {k : ℕ} (s t : Fin k → Fin 24) :
    2 * (1 - 5 * r) / (1 - r) ≤
      ∑ i : Fin 3, ((P b i - P a i : ℤ) : ℝ) * (pt r b t i - pt r a s i) := by
  have hr1 : r < 1 := by linarith
  have hpos : 0 < 1 - r := by linarith
  -- d · d = 2
  have hdd : ∑ i : Fin 3, ((P b i - P a i : ℤ) : ℝ) * ((P b i : ℝ) - P a i) = 2 := by
    have h := hab
    unfold ringPair sqd at h
    have : (∑ i : Fin 3, ((P b i - P a i) ^ 2 : ℤ) : ℝ) = 2 := by exact_mod_cast h
    rw [← this]
    push_cast
    refine Finset.sum_congr rfl (fun i _ => by ring)
  -- each digit term: d · (P (t j) − P (s j)) ≥ −8
  have hstep : ∀ j : Fin k, (-8 : ℝ) ≤
      ∑ i : Fin 3, ((P b i - P a i : ℤ) : ℝ) * ((P (t j) i : ℝ) - P (s j) i) := by
    intro j
    have h1' := ring_spread a b hab (t j)
    have h2' := ring_spread a b hab (s j)
    have e1 : (∑ i : Fin 3, ((P b i - P a i) * P (t j) i : ℤ) : ℝ) ≥ -4 := by
      have := (abs_le.mp h1').1; exact_mod_cast this
    have e2 : (∑ i : Fin 3, ((P b i - P a i) * P (s j) i : ℤ) : ℝ) ≤ 4 := by
      have := (abs_le.mp h2').2; exact_mod_cast this
    push_cast at e1 e2
    have : ∑ i : Fin 3, ((P b i - P a i : ℤ) : ℝ) * ((P (t j) i : ℝ) - P (s j) i) =
        ∑ i : Fin 3, ((P b i : ℝ) - P a i) * P (t j) i - ∑ i : Fin 3, ((P b i : ℝ) - P a i) * P (s j) i := by
      rw [← Finset.sum_sub_distrib]; push_cast; refine Finset.sum_congr rfl (fun i _ => by ring)
    rw [this]; linarith
  -- the geometric sum of the digit weights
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
  -- expand the separation
  have hexp : ∑ i : Fin 3, ((P b i - P a i : ℤ) : ℝ) * (pt r b t i - pt r a s i) =
      2 + ∑ j : Fin k, r ^ (j.val + 1) *
        ∑ i : Fin 3, ((P b i - P a i : ℤ) : ℝ) * ((P (t j) i : ℝ) - P (s j) i) := by
    rw [← hdd]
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
  rw [hexp]
  have hlow : ∑ j : Fin k, r ^ (j.val + 1) * (-8) ≤ ∑ j : Fin k, r ^ (j.val + 1) *
      ∑ i : Fin 3, ((P b i - P a i : ℤ) : ℝ) * ((P (t j) i : ℝ) - P (s j) i) :=
    Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hstep j) (pow_nonneg h0 _))
  rw [← Finset.sum_mul] at hlow
  have key : 2 * (1 - 5 * r) / (1 - r) = 2 - 8 * (r / (1 - r)) := by field_simp; ring
  rw [key]
  nlinarith [hgeom, hlow]

end BFormation
