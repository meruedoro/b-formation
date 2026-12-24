import Mathlib
import BFormationLean.DepthGap

/-!
# The ring gap at finite depth as a distance (B formation)

`DepthGap.depth_lower` bounds the separation of two ring-neighbour worlds along d = P b − P a. Here the step to
the distance is made: by Cauchy–Schwarz (|d|² = 2, doubled units), for 0 ≤ r ≤ 1/5, every depth and all digits,

  Σ_i (pt r b t i − pt r a s i)² ≥ 2·(1 − 4S)²,   S = Σ_{j<k} r^(j+1).

So the two points are at least (1 − 4S)·√2 apart in doubled units, i.e. (1 − 4S)/√2 in ordinary units; with
`DepthGap.depth_attained` this value is reached. Left to the text: the closed form of S and the square root.
-/

namespace BFormation

open Finset

/-- Cauchy–Schwarz in three terms. -/
theorem cs3 (d0 d1 d2 x0 x1 x2 : ℝ) :
    (d0 * x0 + d1 * x1 + d2 * x2) ^ 2 ≤ (d0 ^ 2 + d1 ^ 2 + d2 ^ 2) * (x0 ^ 2 + x1 ^ 2 + x2 ^ 2) := by
  nlinarith [sq_nonneg (d0 * x1 - d1 * x0), sq_nonneg (d0 * x2 - d2 * x0), sq_nonneg (d1 * x2 - d2 * x1)]

/-- **Finite depth, distance form.** The squared distance of the two points is at least 2·(1 − 4S)². -/
theorem depth_dist (a b : Fin 24) (hab : ringPair a b) (r : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 1 / 5) {k : ℕ}
    (s t : Fin k → Fin 24) :
    2 * (1 - 4 * ∑ j : Fin k, r ^ (j.val + 1)) ^ 2 ≤ ∑ i : Fin 3, (pt r b t i - pt r a s i) ^ 2 := by
  have hL := depth_lower a b hab r h0 s t
  have hn := depth_nonneg r h0 h1 k
  have hdd := ring_dd a b hab
  rw [Fin.sum_univ_three] at hL hdd ⊢
  have hsq : ((P b 0 - P a 0 : ℤ) : ℝ) ^ 2 + ((P b 1 - P a 1 : ℤ) : ℝ) ^ 2 +
      ((P b 2 - P a 2 : ℤ) : ℝ) ^ 2 = 2 := by
    push_cast
    push_cast at hdd
    nlinarith [hdd]
  have cs := cs3 ((P b 0 - P a 0 : ℤ) : ℝ) ((P b 1 - P a 1 : ℤ) : ℝ) ((P b 2 - P a 2 : ℤ) : ℝ)
    (pt r b t 0 - pt r a s 0) (pt r b t 1 - pt r a s 1) (pt r b t 2 - pt r a s 2)
  rw [hsq] at cs
  have hpos : (0 : ℝ) ≤ ((P b 0 - P a 0 : ℤ) : ℝ) * (pt r b t 0 - pt r a s 0) +
      ((P b 1 - P a 1 : ℤ) : ℝ) * (pt r b t 1 - pt r a s 1) +
      ((P b 2 - P a 2 : ℤ) : ℝ) * (pt r b t 2 - pt r a s 2) +
      2 * (1 - 4 * ∑ j : Fin k, r ^ (j.val + 1)) := by linarith
  nlinarith [cs, mul_nonneg (sub_nonneg.mpr hL) hpos]

end BFormation
