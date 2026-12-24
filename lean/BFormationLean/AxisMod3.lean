import Mathlib
import BFormationLean.Join
import BFormationLean.Contact

/-!
# The mod-3 law: in every full day the three axis counts are equal mod 3 (B formation)

A day is a closed tour through all 24 positions, one quarter turn per step. Positions are the doubled
bend points `P j` (the list `pts` of `Contact.lean`). Step `i` turns position `σ i` about axis `ax i`
into position `σ (i + 1)` (indices mod 24, so the tour closes). Counting the steps about each axis,
n₀ ≡ n₁ ≡ n₂ (mod 3). The turn-order rule is not needed.

Proof idea: the spine lies along one axis. A quarter turn about axis a keeps axis a and swaps the
other two, so the spine's axis s goes to 2a − s (mod 3): s_before + s_after ≡ 2a. Summed over a
closed day that visits every position once: 2 Σ a ≡ 2 Σ (spine axes of all 24 positions) ≡ 0,
because each axis is the spine of 8 positions. So Σ a ≡ n₁ + 2 n₂ ≡ 0, and with n₀ + n₁ + n₂ = 24
this gives n₀ ≡ n₁ ≡ n₂.
-/

namespace BFormation

open Finset

/-- The 24 doubled bend points, indexed by `Fin 24` (same order as `pts`). -/
def P : Fin 24 → Fin 3 → ℤ :=
  ![![-3, -1, 0], ![-3, 0, -1], ![-3, 0, 1], ![-3, 1, 0], ![-1, -3, 0], ![-1, 0, -3],
    ![-1, 0, 3], ![-1, 3, 0], ![0, -3, -1], ![0, -3, 1], ![0, -1, -3], ![0, -1, 3],
    ![0, 1, -3], ![0, 1, 3], ![0, 3, -1], ![0, 3, 1], ![1, -3, 0], ![1, 0, -3],
    ![1, 0, 3], ![1, 3, 0], ![3, -1, 0], ![3, 0, -1], ![3, 0, 1], ![3, 1, 0]]

/-- `P` lists exactly the points of `pts`. -/
theorem P_eq_pts : List.ofFn P = pts := by
  decide

/-- The axis the spine lies along: the coordinate equal to ±3. -/
def spineAx (v : Fin 3 → ℤ) : ZMod 3 :=
  if v 0 = 3 ∨ v 0 = -3 then 0 else if v 1 = 3 ∨ v 1 = -3 then 1 else 2

/-- **Key step.** A quarter turn about axis `a` takes spine axis `s` to `2a − s`:
spine axis before + spine axis after = 2a (mod 3). -/
theorem spine_step : ∀ (j : Fin 24) (a : Fin 3) (s : Bool),
    spineAx (P j) + spineAx (app (qt a s) (P j)) = 2 * (a.val : ZMod 3) := by
  decide

/-- Each axis is the spine of 8 positions, so the spine axes add up to 0 (mod 3). -/
theorem spine_sum : ∑ j : Fin 24, spineAx (P j) = 0 := by
  decide

/-- **The mod-3 law.** In every closed tour through all 24 positions (any turns, rule or not),
the numbers of steps about the three axes are equal mod 3. -/
theorem axis_counts_mod3 (σ : Equiv.Perm (Fin 24)) (ax : Fin 24 → Fin 3) (sg : Fin 24 → Bool)
    (step : ∀ i, app (qt (ax i) (sg i)) (P (σ i)) = P (σ (i + 1))) :
    ((univ.filter (fun i => ax i = 0)).card : ZMod 3) = (univ.filter (fun i => ax i = 1)).card ∧
    ((univ.filter (fun i => ax i = 1)).card : ZMod 3) = (univ.filter (fun i => ax i = 2)).card := by
  -- each step: spine(σ i) + spine(σ (i+1)) = 2 (ax i)
  have h1 : ∀ i, spineAx (P (σ i)) + spineAx (P (σ (i + 1))) = 2 * ((ax i).val : ZMod 3) := by
    intro i
    rw [← step i]
    exact spine_step (σ i) (ax i) (sg i)
  -- sum over the day
  have hshift : ∑ i, spineAx (P (σ (i + 1))) = ∑ i, spineAx (P (σ i)) :=
    Fintype.sum_equiv (Equiv.addRight 1) _ _ (fun _ => rfl)
  have hperm : ∑ i, spineAx (P (σ i)) = 0 := by
    rw [Equiv.sum_comp σ (fun j => spineAx (P j))]
    exact spine_sum
  have h2 : ∑ i, 2 * ((ax i).val : ZMod 3) = 0 := by
    rw [← Finset.sum_congr rfl (fun i _ => h1 i), Finset.sum_add_distrib, hshift, hperm, add_zero]
  have h3 : ∑ i, ((ax i).val : ZMod 3) = 0 := by
    rw [← Finset.mul_sum] at h2
    have : (2 : ZMod 3) * 2 = 1 := by decide
    calc ∑ i, ((ax i).val : ZMod 3) = 2 * (2 * ∑ i, ((ax i).val : ZMod 3)) := by
            rw [← mul_assoc, this, one_mul]
      _ = 0 := by rw [h2, mul_zero]
  -- regroup the sum by axis
  set n : Fin 3 → ℕ := fun k => (univ.filter (fun i => ax i = k)).card with hn
  have hfib : ∑ i, ((ax i).val : ZMod 3) = ∑ k : Fin 3, (n k : ZMod 3) * (k.val : ZMod 3) := by
    rw [← Finset.sum_fiberwise univ ax (fun i => ((ax i).val : ZMod 3))]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Finset.sum_congr rfl (fun i hi => by rw [(Finset.mem_filter.1 hi).2])]
    simp [hn, Finset.sum_const, nsmul_eq_mul]
  have htot : ∑ k : Fin 3, (n k : ZMod 3) = 24 := by
    have := Finset.card_eq_sum_card_fiberwise (s := (univ : Finset (Fin 24))) (t := univ)
      (f := ax) (fun _ _ => Finset.mem_univ _)
    simp only [Finset.card_univ, Fintype.card_fin] at this
    have h' : ∑ k : Fin 3, n k = 24 := this.symm
    rw [← Nat.cast_sum, h', Nat.cast_ofNat]
  rw [h3, Fin.sum_univ_three] at hfib
  rw [Fin.sum_univ_three] at htot
  -- finish in ZMod 3: x₁ + 2 x₂ = 0 and x₀ + x₁ + x₂ = 0 give x₀ = x₁ = x₂
  generalize (n 0 : ZMod 3) = x₀ at hfib htot ⊢
  generalize (n 1 : ZMod 3) = x₁ at hfib htot ⊢
  generalize (n 2 : ZMod 3) = x₂ at hfib htot ⊢
  have h24 : (24 : ZMod 3) = 0 := by decide
  rw [h24] at htot
  revert x₀ x₁ x₂
  decide

end BFormation
