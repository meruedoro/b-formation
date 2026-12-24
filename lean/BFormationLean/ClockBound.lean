/-!
# The clock gap at a contact is at least 3 + 1/575 units when every level is joined

Two addresses meet in space and first differ at some digit. Let `D k` be the gap between their integer base-24
prefixes k digits further on (`D 0 = 1`), and `i k`, `l k` their next digits (left, right), so
D (k + 1) = 24·D k + l k − i k.

Hypotheses (proved elsewhere unless marked by hand):
- digits lie in 0 … 23;
- a walk of quarter turns between the two contact tails has at least 3 steps (`ContactWalk`,
  `contact_walk_ge_three`); that this walk has (23 − i 0) + l 0 steps, the left world running on to its end
  before the right one starts, is by hand; together (23 − i 0) + l 0 ≥ 3;
- with every consecutive world of a level joined (G), consecutive gaps have opposite parity (`ClockParity`).

`gap_bound`: then for every N, D (N + 1) ≥ 3·24^N + 1 + B N, where B N = Σ 24^(N − m) over even m ≤ N.
Dividing by 24^N and letting N grow (the digits after N can take away at most 1·24^(−N)): the clock gap is at
least 3 + 24^(−2) + 24^(−4) + … = 3 + 1/575 units. GPT's construction shows the constant is sharp.
-/

namespace BFormation.Clock

/-- B N = Σ 24^(N − m) over the even m in 1 … N: one forced unit at every second digit. -/
def B : Nat → Int
  | 0 => 0
  | n + 1 => 24 * B n + (if (n + 1) % 2 = 0 then 1 else 0)

theorem B_nonneg : ∀ n, 0 ≤ B n := by
  intro n
  induction n with
  | zero => simp [B]
  | succ n ih =>
    simp only [B]
    split <;> omega

/-- The gaps alternate parity from `D 0 = 1`. -/
theorem gap_parity_all (D : Nat → Int) (hD0 : D 0 = 1) (hpar : ∀ k, (D k + D (k + 1)) % 2 = 1) :
    ∀ k, D k % 2 = ((k + 1) % 2 : Nat) := by
  intro k
  induction k with
  | zero => simp [hD0]
  | succ k ih =>
    have h := hpar k
    have hk : ((k + 1 + 1) % 2 : Nat) = 1 - ((k + 1) % 2 : Nat) := by omega
    rw [hk]
    push_cast
    omega

/-- **Clock bound under joins at every level.** -/
theorem gap_bound (D i l : Nat → Int)
    (hrec : ∀ k, D (k + 1) = 24 * D k + l k - i k)
    (hi : ∀ k, 0 ≤ i k ∧ i k ≤ 23) (hl : ∀ k, 0 ≤ l k ∧ l k ≤ 23)
    (hD0 : D 0 = 1) (hpar : ∀ k, (D k + D (k + 1)) % 2 = 1) (hwalk : 3 ≤ (23 - i 0) + l 0) :
    ∀ N, 3 * 24 ^ N + 1 + B N ≤ D (N + 1) := by
  have hp := gap_parity_all D hD0 hpar
  intro N
  induction N with
  | zero =>
    have h1 := hrec 0
    rw [hD0] at h1
    simp only [B, Int.pow_zero]
    omega
  | succ n ih =>
    have h1 := hrec (n + 1)
    have hi' := hi (n + 1)
    have hl' := hl (n + 1)
    have hpow : (24 : Int) ^ (n + 1) = 24 * 24 ^ n := by rw [Int.pow_succ, Int.mul_comm]
    have hq := hp (n + 1 + 1)
    have hq' := hp (n + 1)
    simp only [B]
    rw [hpow]
    split
    · rename_i hev
      have he : ((n + 1 + 1 + 1) % 2 : Nat) = 0 := by omega
      have he' : ((n + 1 + 1) % 2 : Nat) = 1 := by omega
      rw [he] at hq
      rw [he'] at hq'
      push_cast at hq hq'
      omega
    · omega

end BFormation.Clock
