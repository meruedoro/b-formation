import Mathlib
import BFormationLean.DustLemmas
import BFormationLean.ClockParity

/-!
# A link is exactly a meeting (dust proof, the first hand step)

Doubled coordinates at r = 1/5, as in `DustKernel`. A piece with integer position m has the limit points
m + Σ_{j ≥ 0} 5^-(j+1) · q_j, where the q_j are bend points (`digits`) chosen freely (`limitPt`).

`meet_iff_link`: two different pieces whose positions have even coordinate sums (every piece of every depth does:
`pos_even`) share a limit point exactly when their positions differ by a link.
- Meeting ⇒ link: each tail moves a coordinate by at most 3/4, so the two positions differ by at most 3/2 per
  coordinate. As integers with an even sum, that makes the difference 0 or a link (`small_even`).
- Link ⇒ meeting: constant tails u, v with u − v = 4·(link) (`tails_link`) give the same point, since
  Σ_{j ≥ 0} 5^-(j+1) = 1/4.
This is the step the dust proof took by hand: pieces that meet are exactly pieces whose positions are linked,
so the bound of 16 in `dust` (DustTheorem) applies to groups of meeting pieces. The combination itself and the last
hand step (diameter → point) are now in Lean too: `DustPiece` and `DustPoint` (`bset_totally_disconnected`).
-/

namespace BFormation.DustK

/-- Every link has a continuing tail pair: u − v = 4·l. Finite, checked by the kernel. -/
theorem tails_link : ∀ l ∈ links, ∃ u ∈ digits, ∃ v ∈ digits, u = add v (four l) := by decide

theorem digits_coord_bound : ∀ q ∈ digits, ∀ k < 3, -3 ≤ coord q k ∧ coord q k ≤ 3 := by decide

/-- The weight of digit j: 5^-(j+1). -/
noncomputable def w (j : ℕ) : ℝ := (1 / 5 : ℝ) ^ (j + 1)

theorem w_nonneg (j : ℕ) : 0 ≤ w j := by unfold w; positivity

theorem w_summable : Summable w := by
  have h := (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 5) (by norm_num : (1 / 5 : ℝ) < 1)).mul_left (1 / 5)
  refine h.congr (fun j => ?_)
  unfold w; ring

theorem w_tsum : ∑' j, w j = 1 / 4 := by
  have e : ∀ j, w j = (1 / 5 : ℝ) * (1 / 5 : ℝ) ^ j := fun j => by unfold w; ring
  rw [tsum_congr e, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

/-- A limit point of the piece at position m: coordinate k of m + Σ 5^-(j+1) · s j. -/
noncomputable def limitPt (m : V) (s : ℕ → V) (k : ℕ) : ℝ :=
  (coord m k : ℝ) + ∑' j, w j * (coord (s j) k : ℝ)

/-- A tail of bend points moves a coordinate by at most 3/4. -/
theorem tail_bound (s : ℕ → V) (k : ℕ) (hs : ∀ j, s j ∈ digits) (hk : k < 3) :
    Summable (fun j => w j * (coord (s j) k : ℝ)) ∧
      -(3 / 4) ≤ ∑' j, w j * (coord (s j) k : ℝ) ∧ ∑' j, w j * (coord (s j) k : ℝ) ≤ 3 / 4 := by
  have hw := w_summable
  have hx : ∀ j, (-3 : ℝ) ≤ (coord (s j) k : ℝ) ∧ (coord (s j) k : ℝ) ≤ 3 := by
    intro j
    obtain ⟨h1, h2⟩ := digits_coord_bound (s j) (hs j) k hk
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  -- shift to non-negative terms: w j * (x j + 3) lies in [0, 6 w j]
  have hpos : Summable (fun j => w j * ((coord (s j) k : ℝ) + 3)) := by
    refine Summable.of_nonneg_of_le (fun j => ?_) (fun j => ?_) (hw.mul_left 6)
    · exact mul_nonneg (w_nonneg j) (by linarith [(hx j).1])
    · have := mul_le_mul_of_nonneg_left (by linarith [(hx j).2] : (coord (s j) k : ℝ) + 3 ≤ 6) (w_nonneg j)
      linarith
  have hsum : Summable (fun j => w j * (coord (s j) k : ℝ)) := by
    refine (hpos.sub (hw.mul_left 3)).congr (fun j => ?_)
    ring
  refine ⟨hsum, ?_, ?_⟩
  · have hle : ∀ j, (-3) * w j ≤ w j * (coord (s j) k : ℝ) := by
      intro j
      nlinarith [w_nonneg j, (hx j).1]
    have := hasSum_le hle (hw.mul_left (-3)).hasSum hsum.hasSum
    rw [tsum_mul_left, w_tsum] at this
    linarith
  · have hle : ∀ j, w j * (coord (s j) k : ℝ) ≤ 3 * w j := by
      intro j
      nlinarith [w_nonneg j, (hx j).2]
    have := hasSum_le hle hsum.hasSum (hw.mul_left 3).hasSum
    rw [tsum_mul_left, w_tsum] at this
    linarith

/-- **A link is exactly a meeting.** For different positions with even coordinate sums (as every piece has),
the two pieces share a limit point if and only if their positions differ by a link. -/
theorem meet_iff_link (m n : V) (hm : evenSum m) (hn : evenSum n) (hne : m ≠ n) :
    (∃ s t : ℕ → V, (∀ j, s j ∈ digits) ∧ (∀ j, t j ∈ digits) ∧
        ∀ k < 3, limitPt m s k = limitPt n t k) ↔
      ∃ l ∈ links, n = add m l := by
  constructor
  · rintro ⟨s, t, hs, ht, heq⟩
    -- each coordinate of n − m is at most 1 in size
    have hsmall : ∀ k < 3, -1 ≤ coord n k - coord m k ∧ coord n k - coord m k ≤ 1 := by
      intro k hk
      obtain ⟨-, hs1, hs2⟩ := tail_bound s k hs hk
      obtain ⟨-, ht1, ht2⟩ := tail_bound t k ht hk
      have e := heq k hk
      unfold limitPt at e
      have hreal : ((coord n k - coord m k : ℤ) : ℝ) =
          (∑' j, w j * (coord (s j) k : ℝ)) - ∑' j, w j * (coord (t j) k : ℝ) := by
        push_cast; linarith
      constructor
      · by_contra hc
        push_neg at hc
        have : ((coord n k - coord m k : ℤ) : ℝ) ≤ -2 := by exact_mod_cast (by omega : coord n k - coord m k ≤ -2)
        linarith
      · by_contra hc
        push_neg at hc
        have : (2 : ℝ) ≤ ((coord n k - coord m k : ℤ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ coord n k - coord m k)
        linarith
    have h0 := hsmall 0 (by norm_num)
    have h1 := hsmall 1 (by norm_num)
    have h2 := hsmall 2 (by norm_num)
    simp only [coord] at h0 h1 h2
    have hev : ((n.1 - m.1) + (n.2.1 - m.2.1) + (n.2.2 - m.2.2)) % 2 = 0 := by
      simp only [evenSum] at hm hn; omega
    rcases small_even (n.1 - m.1) (n.2.1 - m.2.1) (n.2.2 - m.2.2) h0 h1 h2 hev with hz | hl
    · exfalso
      apply hne
      simp only [Prod.mk.injEq] at hz
      obtain ⟨e1, e2, e3⟩ := hz
      exact Prod.ext (by omega) (Prod.ext (by omega) (by omega))
    · refine ⟨_, hl, ?_⟩
      simp only [add, Prod.ext_iff]
      refine ⟨?_, ?_, ?_⟩ <;> omega
  · rintro ⟨l, hl, rfl⟩
    obtain ⟨u, hu, v, hv, huv⟩ := tails_link l hl
    refine ⟨fun _ => u, fun _ => v, fun _ => hu, fun _ => hv, fun k hk => ?_⟩
    unfold limitPt
    rw [tsum_mul_right, tsum_mul_right, w_tsum]
    have hc : (coord u k : ℝ) = (coord v k : ℝ) + 4 * (coord l k : ℝ) := by
      rw [huv]
      have : coord (add v (four l)) k = coord v k + 4 * coord l k := by
        match k, hk with
        | 0, _ => rfl
        | 1, _ => rfl
        | 2, _ => rfl
      rw [this]; push_cast; ring
    have hm' : (coord (add m l) k : ℝ) = (coord m k : ℝ) + (coord l k : ℝ) := by
      have : coord (add m l) k = coord m k + coord l k := coord_add m l k
      rw [this]; push_cast; ring
    rw [hc, hm']
    ring

end BFormation.DustK
