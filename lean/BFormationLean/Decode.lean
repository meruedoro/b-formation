import Mathlib
import BFormationLean.AxisMod3

/-!
# Every finite address reads back from its point (B formation, r = 1/5)

Positions are the 24 doubled bend points `P q` (`AxisMod3.lean`). At size ratio 1/5 the point of an
address (q₁, …, q_k) (outermost first) is Σ 5^-(i-1) p_{q_i}. Doubled and scaled by 5^(k-1) it is the
integer vector `pos` = Σ 5^(k-i) P q_i, built by "times 5, add the next digit".

Read-back: the last digit is the one whose doubled bend point has the same remainders mod 5 as `pos`
(all 24 differ mod 5); subtract it, divide by 5, repeat. Proven here for every depth: `decode` returns
the address, and two addresses of equal length with the same point are equal.

Lists below are innermost digit first (`posRev`, `decodeRev`); `pos` and `decode` use the usual order.
-/

namespace BFormation

/-- Integer position of an address given innermost digit first: (q :: r) ↦ 5 · pos r + P q. -/
def posRev : List (Fin 24) → Fin 3 → ℤ
  | [] => fun _ => 0
  | q :: r => fun i => 5 * posRev r i + P q i

/-- Integer position of an address, outermost digit first: Σ 5^(k-i) P q_i. -/
def pos (a : List (Fin 24)) : Fin 3 → ℤ := posRev a.reverse

/-- The digit whose doubled bend point has remainders `w` mod 5 (0 if none). -/
def digitRes (w : Fin 3 → ℤ) : Fin 24 :=
  ((List.finRange 24).find? (fun j => decide (∀ i, P j i % 5 = w i))).getD 0

/-- The last digit of a position: read its remainders mod 5. -/
def digitOf (v : Fin 3 → ℤ) : Fin 24 := digitRes (fun i => v i % 5)

/-- The 24 doubled bend points have 24 different remainder vectors mod 5. -/
theorem res_injective : ∀ a b : Fin 24, (∀ i, P a i % 5 = P b i % 5) → a = b := by
  decide

/-- Reading the remainders of a bend point gives that bend point back. -/
theorem digitRes_P : ∀ q : Fin 24, digitRes (fun i => P q i % 5) = q := by
  decide

/-- Read back, innermost digit first: k digits from a position. -/
def decodeRev : ℕ → (Fin 3 → ℤ) → List (Fin 24)
  | 0, _ => []
  | k + 1, v => digitOf v :: decodeRev k (fun i => (v i - P (digitOf v) i) / 5)

/-- Read back, outermost digit first. -/
def decode (k : ℕ) (v : Fin 3 → ℤ) : List (Fin 24) := (decodeRev k v).reverse

/-- The last digit is read correctly. -/
theorem digitOf_posRev (q : Fin 24) (r : List (Fin 24)) : digitOf (posRev (q :: r)) = q := by
  have h : (fun i => posRev (q :: r) i % 5) = (fun i => P q i % 5) := by
    funext i
    simp only [posRev]
    omega
  unfold digitOf
  rw [h]
  exact digitRes_P q

/-- **Read-back, innermost first.** -/
theorem decodeRev_posRev : ∀ r : List (Fin 24), decodeRev r.length (posRev r) = r
  | [] => rfl
  | q :: r => by
    have hq := digitOf_posRev q r
    have hdiv : (fun i => (posRev (q :: r) i - P q i) / 5) = posRev r := by
      funext i
      simp only [posRev]
      omega
    simp only [List.length_cons, decodeRev, hq, hdiv, decodeRev_posRev r]

/-- **Read-back.** At r = 1/5 every finite address is recovered from its point and its depth. -/
theorem decode_pos (a : List (Fin 24)) : decode a.length (pos a) = a := by
  unfold decode pos
  rw [← List.length_reverse, decodeRev_posRev, List.reverse_reverse]

/-- **No collisions.** Two addresses of equal depth with the same point are the same address. -/
theorem pos_injective (a b : List (Fin 24)) (hl : a.length = b.length) (h : pos a = pos b) : a = b := by
  have ha := decode_pos a
  have hb := decode_pos b
  rw [hl, h] at ha
  rw [← ha, hb]

end BFormation
