import Mathlib
import BFormationLean.RingGap

/-!
# Theorem 1: for 0 < r ≤ 1/5, different addresses of equal length give different points (B formation)

Doubled coordinates: the 24 bend points are `P q` (signed permutations of (3, 1, 0)). The point of an address
(q₁, q₂, …, q_k), outermost digit first, is `apt r [q₁, …, q_k]` = P q₁ + r·(P q₂ + r·(P q₃ + …)) = Σ r^(i−1)·P q_i.

`threshold`: for every 0 < r ≤ 1/5 and every depth, two addresses of the same length with the same point are equal.

Proof, by the first digit where the addresses differ:
- every coordinate of a point is less than 15/4 in size, and along the direction d between two ring neighbours
  the point is less than 5 in size (`lin_bound`: each digit adds at most m, the rest is scaled by r ≤ 1/5);
- if the first digits x ≠ y are not ring neighbours, some coordinate of P x − P y is at least 2 in size
  (`far_coord`), but r·(difference of the two tails) is less than 3/2 in that coordinate;
- if they are ring neighbours, d·(P x − P y) = −2, but r·(d·tails) is less than 2 in size;
- if the first digits are equal, divide by r and go on with the rest (induction).
Finite facts by `decide`; the rest is arithmetic of real numbers. Not proved here: sharpness (the roots of −1 + 4r + … + 4r^(k−1)), which is the content of `DepthGap.depth_attained` at r = 1/5 in the limit.
-/

namespace BFormation

/-- The point of an address (outermost digit first), in doubled coordinates: P q₁ + r·(P q₂ + r·(…)). -/
def apt (r : ℝ) : List (Fin 24) → Fin 3 → ℝ
  | [] => fun _ => 0
  | q :: qs => fun i => (P q i : ℝ) + r * apt r qs i

theorem apt_nil (r : ℝ) (i : Fin 3) : apt r [] i = 0 := rfl

theorem apt_cons (r : ℝ) (q : Fin 24) (qs : List (Fin 24)) (i : Fin 3) :
    apt r (q :: qs) i = (P q i : ℝ) + r * apt r qs i := rfl

/-- Every coordinate of a bend point lies between −3 and 3. -/
theorem coord_bound : ∀ q : Fin 24,
    (-3 ≤ P q 0 ∧ P q 0 ≤ 3) ∧ (-3 ≤ P q 1 ∧ P q 1 ≤ 3) ∧ (-3 ≤ P q 2 ∧ P q 2 ≤ 3) := by
  decide

/-- Two different bend points that are not ring neighbours differ by at least 2 in some coordinate. -/
theorem far_coord : ∀ a b : Fin 24, a ≠ b → ¬ ringPair a b →
    2 ≤ |P a 0 - P b 0| ∨ 2 ≤ |P a 1 - P b 1| ∨ 2 ≤ |P a 2 - P b 2| := by
  decide

/-- Ring neighbours: d = P b − P a has d·d = 2, and every bend point has |d·P q| ≤ 4. -/
theorem ring_facts : ∀ a b : Fin 24, ringPair a b →
    (P b 0 - P a 0) ^ 2 + (P b 1 - P a 1) ^ 2 + (P b 2 - P a 2) ^ 2 = 2 ∧
    ∀ q : Fin 24,
      -4 ≤ (P b 0 - P a 0) * P q 0 + (P b 1 - P a 1) * P q 1 + (P b 2 - P a 2) * P q 2 ∧
      (P b 0 - P a 0) * P q 0 + (P b 1 - P a 1) * P q 1 + (P b 2 - P a 2) * P q 2 ≤ 4 := by
  decide

/-- If every digit has |c·P q| ≤ m, then every point has |c·point| < (5/4)·m, for 0 < r ≤ 1/5. -/
theorem lin_bound (r : ℝ) (h0 : 0 < r) (h1 : r ≤ 1 / 5) (c0 c1 c2 m : ℝ) (hm : 0 < m)
    (hc : ∀ q : Fin 24, -m ≤ c0 * (P q 0 : ℝ) + c1 * (P q 1 : ℝ) + c2 * (P q 2 : ℝ) ∧
      c0 * (P q 0 : ℝ) + c1 * (P q 1 : ℝ) + c2 * (P q 2 : ℝ) ≤ m) :
    ∀ l : List (Fin 24), -(5 / 4 * m) < c0 * apt r l 0 + c1 * apt r l 1 + c2 * apt r l 2 ∧
      c0 * apt r l 0 + c1 * apt r l 1 + c2 * apt r l 2 < 5 / 4 * m := by
  intro l
  induction l with
  | nil =>
    simp only [apt_nil]
    constructor <;> linarith
  | cons q qs ih =>
    simp only [apt_cons]
    have hq := hc q
    constructor <;> nlinarith [ih.1, ih.2, hq.1, hq.2]

/-- Every coordinate of a point is less than 15/4 in size, for 0 < r ≤ 1/5. -/
theorem apt_coord (r : ℝ) (h0 : 0 < r) (h1 : r ≤ 1 / 5) (l : List (Fin 24)) :
    (-(15 / 4) < apt r l 0 ∧ apt r l 0 < 15 / 4) ∧ (-(15 / 4) < apt r l 1 ∧ apt r l 1 < 15 / 4) ∧
      (-(15 / 4) < apt r l 2 ∧ apt r l 2 < 15 / 4) := by
  have k0 := lin_bound r h0 h1 1 0 0 3 (by norm_num) (fun q => by
    have a1 : (-3 : ℝ) ≤ (P q 0 : ℝ) := by exact_mod_cast (coord_bound q).1.1
    have a2 : (P q 0 : ℝ) ≤ 3 := by exact_mod_cast (coord_bound q).1.2
    constructor <;> linarith) l
  have k1 := lin_bound r h0 h1 0 1 0 3 (by norm_num) (fun q => by
    have a1 : (-3 : ℝ) ≤ (P q 1 : ℝ) := by exact_mod_cast (coord_bound q).2.1.1
    have a2 : (P q 1 : ℝ) ≤ 3 := by exact_mod_cast (coord_bound q).2.1.2
    constructor <;> linarith) l
  have k2 := lin_bound r h0 h1 0 0 1 3 (by norm_num) (fun q => by
    have a1 : (-3 : ℝ) ≤ (P q 2 : ℝ) := by exact_mod_cast (coord_bound q).2.2.1
    have a2 : (P q 2 : ℝ) ≤ 3 := by exact_mod_cast (coord_bound q).2.2.2
    constructor <;> linarith) l
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · linarith [k0.1]
  · linarith [k0.2]
  · linarith [k1.1]
  · linarith [k1.2]
  · linarith [k2.1]
  · linarith [k2.2]

/-- A whole-number difference of size at least 2 cannot equal r·(B − A) with |A|, |B| < 15/4 and 0 < r ≤ 1/5. -/
theorem far_contra (r : ℝ) (h0 : 0 < r) (h1 : r ≤ 1 / 5) (d : ℤ) (hd : 2 ≤ |d|) (A B : ℝ)
    (hA : -(15 / 4) < A ∧ A < 15 / 4) (hB : -(15 / 4) < B ∧ B < 15 / 4)
    (h : (d : ℝ) = r * (B - A)) : False := by
  rcases le_abs.mp hd with hp | hn
  · have hR : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hp
    nlinarith [hA.1, hA.2, hB.1, hB.2]
  · have hR : (2 : ℝ) ≤ -(d : ℝ) := by exact_mod_cast hn
    nlinarith [hA.1, hA.2, hB.1, hB.2]

/-- Ring neighbours: with c = v − u, c·c = 2 and |c·X|, |c·Y| < 5, the equations u + r·X = v + r·Y
(coordinate by coordinate) are impossible for 0 < r ≤ 1/5. -/
theorem ring_contra (r : ℝ) (h0 : 0 < r) (h1 : r ≤ 1 / 5) (u0 u1 u2 v0 v1 v2 X0 X1 X2 Y0 Y1 Y2 : ℝ)
    (hsq : (v0 - u0) ^ 2 + (v1 - u1) ^ 2 + (v2 - u2) ^ 2 = 2)
    (e0 : u0 + r * X0 = v0 + r * Y0) (e1 : u1 + r * X1 = v1 + r * Y1) (e2 : u2 + r * X2 = v2 + r * Y2)
    (hX : -5 < (v0 - u0) * X0 + (v1 - u1) * X1 + (v2 - u2) * X2 ∧
      (v0 - u0) * X0 + (v1 - u1) * X1 + (v2 - u2) * X2 < 5)
    (hY : -5 < (v0 - u0) * Y0 + (v1 - u1) * Y1 + (v2 - u2) * Y2 ∧
      (v0 - u0) * Y0 + (v1 - u1) * Y1 + (v2 - u2) * Y2 < 5) : False := by
  have m0 : (u0 + r * X0) * (v0 - u0) = (v0 + r * Y0) * (v0 - u0) := by rw [e0]
  have m1 : (u1 + r * X1) * (v1 - u1) = (v1 + r * Y1) * (v1 - u1) := by rw [e1]
  have m2 : (u2 + r * X2) * (v2 - u2) = (v2 + r * Y2) * (v2 - u2) := by rw [e2]
  nlinarith [hX.1, hX.2, hY.1, hY.2, m0, m1, m2, hsq]

/-- **Theorem 1.** For 0 < r ≤ 1/5, two addresses of the same length with the same point are the same address. -/
theorem threshold (r : ℝ) (h0 : 0 < r) (h1 : r ≤ 1 / 5) :
    ∀ a b : List (Fin 24), a.length = b.length → apt r a = apt r b → a = b := by
  intro a
  induction a with
  | nil =>
    intro b hl _
    cases b with
    | nil => rfl
    | cons y ys => simp at hl
  | cons x xs ih =>
    intro b hl h
    cases b with
    | nil => simp at hl
    | cons y ys =>
      have hl' : xs.length = ys.length := by simpa using hl
      have hi : ∀ i : Fin 3, (P x i : ℝ) + r * apt r xs i = (P y i : ℝ) + r * apt r ys i := by
        intro i
        have hc := congrFun h i
        simpa only [apt_cons] using hc
      by_cases hxy : x = y
      · subst hxy
        have hs : apt r xs = apt r ys := by
          funext i
          have h2 : r * apt r xs i = r * apt r ys i := by linarith [hi i]
          exact mul_left_cancel₀ (ne_of_gt h0) h2
        rw [ih ys hl' hs]
      · exfalso
        obtain ⟨hx0, hx1, hx2⟩ := apt_coord r h0 h1 xs
        obtain ⟨hy0, hy1, hy2⟩ := apt_coord r h0 h1 ys
        by_cases hring : ringPair x y
        · obtain ⟨hsq, hsp⟩ := ring_facts x y hring
          have hc : ∀ q : Fin 24,
              -4 ≤ ((P y 0 : ℝ) - (P x 0 : ℝ)) * (P q 0 : ℝ) + ((P y 1 : ℝ) - (P x 1 : ℝ)) * (P q 1 : ℝ) +
                ((P y 2 : ℝ) - (P x 2 : ℝ)) * (P q 2 : ℝ) ∧
              ((P y 0 : ℝ) - (P x 0 : ℝ)) * (P q 0 : ℝ) + ((P y 1 : ℝ) - (P x 1 : ℝ)) * (P q 1 : ℝ) +
                ((P y 2 : ℝ) - (P x 2 : ℝ)) * (P q 2 : ℝ) ≤ 4 := by
            intro q
            constructor
            · exact_mod_cast (hsp q).1
            · exact_mod_cast (hsp q).2
          have kx := lin_bound r h0 h1 ((P y 0 : ℝ) - (P x 0 : ℝ)) ((P y 1 : ℝ) - (P x 1 : ℝ))
            ((P y 2 : ℝ) - (P x 2 : ℝ)) 4 (by norm_num) hc xs
          have ky := lin_bound r h0 h1 ((P y 0 : ℝ) - (P x 0 : ℝ)) ((P y 1 : ℝ) - (P x 1 : ℝ))
            ((P y 2 : ℝ) - (P x 2 : ℝ)) 4 (by norm_num) hc ys
          have hsqR : ((P y 0 : ℝ) - (P x 0 : ℝ)) ^ 2 + ((P y 1 : ℝ) - (P x 1 : ℝ)) ^ 2 +
              ((P y 2 : ℝ) - (P x 2 : ℝ)) ^ 2 = 2 := by exact_mod_cast hsq
          exact ring_contra r h0 h1 (P x 0 : ℝ) (P x 1 : ℝ) (P x 2 : ℝ) (P y 0 : ℝ) (P y 1 : ℝ) (P y 2 : ℝ)
            (apt r xs 0) (apt r xs 1) (apt r xs 2) (apt r ys 0) (apt r ys 1) (apt r ys 2)
            hsqR (hi 0) (hi 1) (hi 2)
            ⟨by linarith [kx.1], by linarith [kx.2]⟩ ⟨by linarith [ky.1], by linarith [ky.2]⟩
        · rcases far_coord x y hxy hring with hf | hf | hf
          · exact far_contra r h0 h1 (P x 0 - P y 0) hf (apt r xs 0) (apt r ys 0) hx0 hy0
              (by push_cast; linarith [hi 0])
          · exact far_contra r h0 h1 (P x 1 - P y 1) hf (apt r xs 1) (apt r ys 1) hx1 hy1
              (by push_cast; linarith [hi 1])
          · exact far_contra r h0 h1 (P x 2 - P y 2) hf (apt r xs 2) (apt r ys 2) hx2 hy2
              (by push_cast; linarith [hi 2])

end BFormation
