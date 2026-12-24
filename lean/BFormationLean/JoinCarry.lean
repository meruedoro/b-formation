import BFormationLean.DustKernel

/-!
# The join rule keeps touching places apart in address number (suggested by GPT)

Doubled coordinates at r = 1/5: an address with bend points p₀, p₁, …, pₙ₊₁ (each one of the 24 `digits`) has
the position X = 5^(n+1)·p₀ + 5^n·p₁ + … + pₙ₊₁ (`horner`).

Two different address numbers are equal only through a carry: (…, s, 23, 23, …) and (…, s+1, 0, 0, …). The
first differing bend points are p₀ ≠ p₀'. The join rule "the next world starts where the last one ended" (J)
makes the next bend points equal: p₁ = p₁'. The rest may differ freely.

`join_apart`: then the two positions differ, at every depth. (The first bend points need not even be bend
points: any two different integer vectors will do. Only the tail must consist of bend points.) In the coordinate where p₀ and p₀' differ, the
first difference is worth at least 5^(n+1), the second is zero, and all the rest together are worth less
than 1.5·5^n. In original units at depth n + 2 the gap stays at least 7/20 in that coordinate (`join_gap`).
-/

namespace BFormation.DustK

/-- Horner along a list of integers: start with `s`, then s ↦ 5s + e for each entry. -/
def hornerZ (s : Int) : List Int → Int
  | [] => s
  | e :: es => hornerZ (5 * s + e) es

/-- Horner along a list of positions. -/
def horner (a : V) : List V → V
  | [] => a
  | q :: qs => horner (add (five a) q) qs

theorem coord_horner (a : V) (t : List V) (c : Nat) :
    coord (horner a t) c = hornerZ (coord a c) (t.map (fun q => coord q c)) := by
  induction t generalizing a with
  | nil => rfl
  | cons q qs ih =>
    simp only [horner, hornerZ, List.map_cons, ih]
    congr 1
    match c with
    | 0 => rfl
    | 1 => rfl
    | _ + 2 => rfl

/-- Horner is linear: the difference of two runs is the run of the differences. -/
theorem hornerZ_sub (s s' : Int) (es es' : List Int) (h : es.length = es'.length) :
    hornerZ s es - hornerZ s' es' = hornerZ (s - s') (List.zipWith (· - ·) es es') := by
  induction es generalizing s s' es' with
  | nil =>
    cases es' with
    | nil => rfl
    | cons _ _ => simp at h
  | cons e es ih =>
    cases es' with
    | nil => simp at h
    | cons e' es' =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      simp only [hornerZ, List.zipWith_cons_cons]
      rw [ih _ _ _ h]
      congr 1
      omega

/-- A run whose entries are at most 6 in size stays within 1.5·(5^n − 1) of 5^n·s. -/
theorem hornerZ_near (s : Int) (es : List Int) (hes : ∀ e ∈ es, -6 ≤ e ∧ e ≤ 6) :
    -(6 * (5 ^ es.length - 1)) ≤ 4 * (hornerZ s es - 5 ^ es.length * s) ∧
    4 * (hornerZ s es - 5 ^ es.length * s) ≤ 6 * (5 ^ es.length - 1) := by
  induction es generalizing s with
  | nil => simp [hornerZ]
  | cons e es ih =>
    have he := hes e (List.mem_cons_self ..)
    have ih' := ih (5 * s + e) (fun x hx => hes x (List.mem_cons_of_mem _ hx))
    simp only [hornerZ, List.length_cons, Int.pow_succ]
    have hP : (0 : Int) ≤ 5 ^ es.length := Int.pow_nonneg (by decide)
    have h1 : 5 ^ es.length * e ≤ 5 ^ es.length * 6 := Int.mul_le_mul_of_nonneg_left he.2 hP
    have h2 : 5 ^ es.length * (-6) ≤ 5 ^ es.length * e := Int.mul_le_mul_of_nonneg_left he.1 hP
    have h3 : 5 ^ es.length * (5 * s + e) = 5 * (5 ^ es.length * s) + 5 ^ es.length * e := by
      rw [Int.mul_add, Int.mul_left_comm]
    have h4 : 5 ^ es.length * 5 * s = 5 * (5 ^ es.length * s) := by
      rw [Int.mul_comm (5 ^ es.length) 5, Int.mul_assoc]
    rw [h3] at ih'
    rw [h4]
    omega

theorem digits_coord_small : ∀ q ∈ digits, ∀ c < 3, -3 ≤ coord q c ∧ coord q c ≤ 3 := by decide

theorem zip_small (es es' : List Int) (h : ∀ e ∈ es, -3 ≤ e ∧ e ≤ 3) (h' : ∀ e ∈ es', -3 ≤ e ∧ e ≤ 3) :
    ∀ x ∈ List.zipWith (· - ·) es es', -6 ≤ x ∧ x ≤ 6 := by
  induction es generalizing es' with
  | nil => simp
  | cons e es ih =>
    cases es' with
    | nil => simp
    | cons e' es' =>
      intro x hx
      simp only [List.zipWith_cons_cons, List.mem_cons] at hx
      rcases hx with rfl | hx
      · have a := h e (List.mem_cons_self ..)
        have b := h' e' (List.mem_cons_self ..)
        omega
      · exact ih es' (fun y hy => h y (List.mem_cons_of_mem _ hy)) (fun y hy => h' y (List.mem_cons_of_mem _ hy)) x hx

theorem coords_small (t : List V) (ht : ∀ q ∈ t, q ∈ digits) (c : Nat) (hc : c < 3) :
    ∀ e ∈ t.map (fun q => coord q c), -3 ≤ e ∧ e ≤ 3 := by
  intro e he
  rw [List.mem_map] at he
  obtain ⟨q, hq, rfl⟩ := he
  exact digits_coord_small q (ht q hq) c hc

/-- **Join rule.** If the first bend points differ and the next ones are equal (J), the two positions differ at
every depth; in a coordinate where the first bend points differ, by more than 3.5·5^n (doubled units). -/
theorem join_gap (p₀ p₀' p₁ : V) (t t' : List V)
    (ht : ∀ q ∈ t, q ∈ digits) (ht' : ∀ q ∈ t', q ∈ digits) (hlen : t.length = t'.length)
    (c : Nat) (hc : c < 3) (hne : coord p₀ c ≠ coord p₀' c) :
    14 * 5 ^ t.length + 6 ≤ 4 * (coord (horner p₀ (p₁ :: t)) c - coord (horner p₀' (p₁ :: t')) c) ∨
    14 * 5 ^ t.length + 6 ≤ 4 * (coord (horner p₀' (p₁ :: t')) c - coord (horner p₀ (p₁ :: t)) c) := by
  rw [coord_horner, coord_horner]
  simp only [List.map_cons, hornerZ]
  have hl : (t.map fun q => coord q c).length = (t'.map fun q => coord q c).length := by simp [hlen]
  have hsub := hornerZ_sub (5 * coord p₀ c + coord p₁ c) (5 * coord p₀' c + coord p₁ c)
    (t.map fun q => coord q c) (t'.map fun q => coord q c) hl
  have hd : 5 * coord p₀ c + coord p₁ c - (5 * coord p₀' c + coord p₁ c) =
      5 * (coord p₀ c - coord p₀' c) := by omega
  rw [hd] at hsub
  have hes := zip_small _ _ (coords_small t ht c hc) (coords_small t' ht' c hc)
  have hn := hornerZ_near (5 * (coord p₀ c - coord p₀' c)) _ hes
  have hlen2 : (List.zipWith (· - ·) (t.map fun q => coord q c) (t'.map fun q => coord q c)).length =
      t.length := by simp [hlen]
  rw [hlen2] at hn
  have hm2 : 5 ^ t.length * (5 * (coord p₀ c - coord p₀' c)) =
      5 * (5 ^ t.length * (coord p₀ c - coord p₀' c)) := Int.mul_left_comm ..
  rw [hm2] at hn
  have hP : (0 : Int) ≤ 5 ^ t.length := Int.pow_nonneg (by decide)
  have hδ : 1 ≤ coord p₀ c - coord p₀' c ∨ coord p₀ c - coord p₀' c ≤ -1 := by omega
  rcases hδ with hδ | hδ
  · left
    have hm : 5 ^ t.length * 1 ≤ 5 ^ t.length * (coord p₀ c - coord p₀' c) :=
      Int.mul_le_mul_of_nonneg_left hδ hP
    omega
  · right
    have hm : 5 ^ t.length * (coord p₀ c - coord p₀' c) ≤ 5 ^ t.length * (-1) :=
      Int.mul_le_mul_of_nonneg_left hδ hP
    omega

/-- **Join rule, short form.** Different first bend points, equal second ones: different places, at every depth. -/
theorem join_apart (p₀ p₀' p₁ : V) (t t' : List V)
    (ht : ∀ q ∈ t, q ∈ digits) (ht' : ∀ q ∈ t', q ∈ digits) (hlen : t.length = t'.length) (hne : p₀ ≠ p₀') :
    horner p₀ (p₁ :: t) ≠ horner p₀' (p₁ :: t') := by
  intro heq
  have hc : ∃ c < 3, coord p₀ c ≠ coord p₀' c := by
    rcases Classical.em (p₀.1 = p₀'.1) with h1 | h1
    · rcases Classical.em (p₀.2.1 = p₀'.2.1) with h2 | h2
      · rcases Classical.em (p₀.2.2 = p₀'.2.2) with h3 | h3
        · exact absurd (Prod.ext h1 (Prod.ext h2 h3)) hne
        · exact ⟨2, by decide, h3⟩
      · exact ⟨1, by decide, h2⟩
    · exact ⟨0, by decide, h1⟩
  obtain ⟨c, hc3, hcne⟩ := hc
  have g := join_gap p₀ p₀' p₁ t t' ht ht' hlen c hc3 hcne
  rw [heq] at g
  have hP : (0 : Int) ≤ 5 ^ t.length := Int.pow_nonneg (by decide)
  omega

end BFormation.DustK
