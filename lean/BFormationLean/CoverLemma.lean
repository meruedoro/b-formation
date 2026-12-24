import Mathlib

/-!
  The covering lemma behind every cell certificate of a solid region:
  if a bounded set S is covered by images of itself under digit-sum maps
  x ↦ f_w + r^m • x (each m ≥ 1, digits from a finite set D, 0 ≤ r < 1),
  then S lies in the attractor K_r = {∑ r^k • d_k : every d_k ∈ D}.
  Levels may differ from point to point (mixed levels).

  Proof: K_r is compact (image of the compact space ℕ → D under a continuous sum),
  invariant under every digit-sum map, and the distance of a point of S to K_r
  shrinks by r at each covering step, so it is 0.

  Not stated here (computed outside Lean): that a given finite
  cell set satisfies the covering hypothesis; that is an exact computation.
-/

open Metric Set Filter Topology

namespace BFormation.Cover

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- `K_r`: every sum `∑ r^k • d k` with all digits in `D`. -/
def attractor (D : Set E) (r : ℝ) : Set E :=
  {x | ∃ d : ℕ → E, (∀ k, d k ∈ D) ∧ HasSum (fun k => r ^ k • d k) x}

/-- The level-`m` digit sum of a word `w`. -/
def wsum (r : ℝ) (m : ℕ) (w : ℕ → E) : E :=
  ∑ j ∈ Finset.range m, r ^ j • w j

/-- Putting a word in front of an address keeps the point in `K_r`. -/
theorem wsum_add_mem {D : Set E} {r : ℝ} (m : ℕ) (w : ℕ → E) (hw : ∀ j < m, w j ∈ D)
    {z : E} (hz : z ∈ attractor D r) : wsum r m w + r ^ m • z ∈ attractor D r := by
  obtain ⟨d, hdD, hd⟩ := hz
  refine ⟨fun k => if k < m then w k else d (k - m), ?_, ?_⟩
  · intro k
    by_cases hk : k < m
    · dsimp only; rw [if_pos hk]; exact hw k hk
    · dsimp only; rw [if_neg hk]; exact hdD _
  · refine (hasSum_nat_add_iff' m).mp ?_
    have h2 : (∑ i ∈ Finset.range m, r ^ i • (if i < m then w i else d (i - m)))
        = wsum r m w :=
      Finset.sum_congr rfl fun i hi => by rw [if_pos (Finset.mem_range.mp hi)]
    convert hd.const_smul (r ^ m) using 1
    · funext n
      have hn : ¬ (n + m < m) := by omega
      simp only [hn, if_false, Nat.add_sub_cancel, pow_add, mul_smul]
      exact smul_comm _ _ _
    · simp only [h2, add_sub_cancel_left]

/-- `K_r` is compact when `D` is finite and `0 ≤ r < 1`. -/
theorem attractor_isCompact {D : Set E} {r : ℝ} (hD : D.Finite) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    IsCompact (attractor D r) := by
  obtain ⟨C, hC⟩ := hD.isBounded.exists_norm_le
  haveI : CompactSpace D := isCompact_iff_compactSpace.mp hD.isCompact
  have hsum : Summable fun k : ℕ => r ^ k * C :=
    (summable_geometric_of_lt_one hr0 hr1).mul_right C
  have hbound : ∀ (k : ℕ) (d : ℕ → D), ‖r ^ k • (d k : E)‖ ≤ r ^ k * C := by
    intro k d
    rw [norm_smul, Real.norm_of_nonneg (pow_nonneg hr0 k)]
    exact mul_le_mul_of_nonneg_left (hC _ (d k).2) (pow_nonneg hr0 k)
  have hcont : Continuous fun d : ℕ → D => ∑' k, r ^ k • (d k : E) :=
    continuous_tsum (fun k => (continuous_subtype_val.comp (continuous_apply k)).const_smul _)
      hsum hbound
  have hrange : attractor D r = Set.range fun d : ℕ → D => ∑' k, r ^ k • (d k : E) := by
    ext x
    constructor
    · rintro ⟨d, hdD, hd⟩
      exact ⟨fun k => ⟨d k, hdD k⟩, hd.tsum_eq⟩
    · rintro ⟨d, rfl⟩
      refine ⟨fun k => d k, fun k => (d k).2, ?_⟩
      exact (Summable.of_norm (Summable.of_nonneg_of_le (fun k => norm_nonneg _)
        (fun k => hbound k d) hsum)).hasSum
  rw [hrange]
  exact isCompact_range hcont

/-- **The covering lemma.** A bounded set covered by its own images under digit-sum maps
(any level `m ≥ 1` per point) lies in `K_r`. -/
theorem subset_attractor_of_cover {D : Set E} {r : ℝ} (hD : D.Finite) (hDne : D.Nonempty)
    (hr0 : 0 ≤ r) (hr1 : r < 1) {S : Set E} (hS : Bornology.IsBounded S)
    (hcov : ∀ x ∈ S, ∃ m : ℕ, 1 ≤ m ∧ ∃ w : ℕ → E, (∀ j < m, w j ∈ D) ∧
      ∃ y ∈ S, x = wsum r m w + r ^ m • y) :
    S ⊆ attractor D r := by
  have hK : IsCompact (attractor D r) := attractor_isCompact hD hr0 hr1
  obtain ⟨d0, hd0⟩ := hDne
  have hk0 : (1 - r)⁻¹ • d0 ∈ attractor D r :=
    ⟨fun _ => d0, fun _ => hd0, (hasSum_geometric_of_lt_one hr0 hr1).smul_const d0⟩
  obtain ⟨R, hR⟩ := hS.subset_closedBall ((1 - r)⁻¹ • d0)
  have key : ∀ n : ℕ, ∀ x ∈ S, infDist x (attractor D r) ≤ r ^ n * R := by
    intro n
    induction n with
    | zero =>
      intro x hx
      simpa using (infDist_le_dist_of_mem hk0).trans (mem_closedBall.mp (hR hx))
    | succ n ih =>
      intro x hx
      obtain ⟨m, hm, w, hw, y, hy, rfl⟩ := hcov x hx
      obtain ⟨z, hzK, hz⟩ := hK.exists_infDist_eq_dist ⟨_, hk0⟩ y
      have hmem : wsum r m w + r ^ m • z ∈ attractor D r := wsum_add_mem m w hw hzK
      have hrm : r ^ m ≤ r := pow_le_of_le_one hr0 hr1.le (by omega)
      calc infDist (wsum r m w + r ^ m • y) (attractor D r)
          ≤ dist (wsum r m w + r ^ m • y) (wsum r m w + r ^ m • z) :=
            infDist_le_dist_of_mem hmem
        _ = r ^ m * dist y z := by
            rw [dist_add_left, dist_smul₀, Real.norm_of_nonneg (pow_nonneg hr0 m)]
        _ = r ^ m * infDist y (attractor D r) := by rw [hz]
        _ ≤ r * infDist y (attractor D r) := mul_le_mul_of_nonneg_right hrm infDist_nonneg
        _ ≤ r * (r ^ n * R) := mul_le_mul_of_nonneg_left (ih y hy) hr0
        _ = r ^ (n + 1) * R := by ring
  intro x hx
  have h0 : infDist x (attractor D r) = 0 := by
    refine le_antisymm ?_ infDist_nonneg
    have ht : Tendsto (fun n : ℕ => r ^ n * R) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).mul_const R
    exact ge_of_tendsto' ht (fun n => key n x hx)
  exact (hK.isClosed.mem_iff_infDist_zero ⟨_, hk0⟩).mpr h0

end BFormation.Cover
