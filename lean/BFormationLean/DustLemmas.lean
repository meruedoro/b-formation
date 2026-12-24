import BFormationLean.DustKernel

/-!
# Dust at r = 1/5, stage B2: the general lemmas

Stage B1′ (`DustKernel.lean`) checked the three shapes once. This file proves the general facts that carry that
one check to every turned and shifted copy of a shape, at every depth. Everything is checked by the kernel:
general lemmas by hand, finite facts by `decide`.

1. *Even sum:* every piece's position, at every depth, has an even coordinate sum (`pos_even`).
2. *Touching children have touching parents:* if two children are linked, their parents are linked or equal
   (`child_link`).
3. *Turning is clean:* a signed permutation turns sums into sums and 5m into 5 times the turned m
   (`symE_add`, `symE_five`); two turns in a row are one turn (`symE_comp`). A *good* turn is one-to-one, keeps
   the 24 bend points and the 12 links; all 48 table turns are good (`good_tab`), and so is any turn made of
   good turns (`good_comp`).
4. *Children follow a copy:* the children of a turned and shifted shape are the turned children of the shape,
   shifted by five times the shift (`copy_child`, `child_copy`).
5. *B1′ carries over:* every copy of a parent's children is covered by copies of its groups (`copy_cover`),
   a copy of a group is a copy of a shape (`copy_grp`), no link leaves a copied group (`copy_closed`), and a
   copy has as many pieces as the shape (`copy_length`).
-/

namespace BFormation.DustK

/-! ## 1. Even sum -/

/-- Positions with an even coordinate sum. -/
def evenSum (v : V) : Prop := (v.1 + v.2.1 + v.2.2) % 2 = 0

instance (v : V) : Decidable (evenSum v) := inferInstanceAs (Decidable ((v.1 + v.2.1 + v.2.2) % 2 = 0))

/-- Pieces of depth k: the root, then the children of the pieces before. -/
def pos : Nat → List V
  | 0 => [(0, 0, 0)]
  | k + 1 => children (pos k)

theorem mem_children {R : List V} {y : V} :
    y ∈ children R ↔ ∃ m ∈ R, ∃ q ∈ digits, y = add (five m) q := by
  simp only [children, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨m, hm, q, hq, rfl⟩; exact ⟨m, hm, q, hq, rfl⟩
  · rintro ⟨m, hm, q, hq, rfl⟩; exact ⟨m, hm, q, hq, rfl⟩

theorem digits_even : ∀ q ∈ digits, evenSum q := by decide

theorem links_even : ∀ l ∈ links, evenSum l := by decide

theorem even_child {m q : V} (hm : evenSum m) (hq : evenSum q) : evenSum (add (five m) q) := by
  simp only [evenSum, add, five] at *
  omega

theorem pos_even : ∀ k, ∀ x ∈ pos k, evenSum x := by
  intro k
  induction k with
  | zero => intro x hx; simp [pos] at hx; subst hx; decide
  | succ k ih =>
    intro x hx
    obtain ⟨m, hm, q, hq, rfl⟩ := mem_children.1 hx
    exact even_child (ih m hm) (digits_even q hq)

/-! ## 2. Touching children have touching parents -/

theorem digits_small : ∀ q ∈ digits,
    -3 ≤ q.1 ∧ q.1 ≤ 3 ∧ -3 ≤ q.2.1 ∧ q.2.1 ≤ 3 ∧ -3 ≤ q.2.2 ∧ q.2.2 ≤ 3 := by decide

theorem links_small : ∀ l ∈ links,
    -1 ≤ l.1 ∧ l.1 ≤ 1 ∧ -1 ≤ l.2.1 ∧ l.2.1 ≤ 1 ∧ -1 ≤ l.2.2 ∧ l.2.2 ≤ 1 := by decide

/-- A difference with entries in {−1, 0, 1} and even sum is zero or a link. -/
theorem small_even (a b c : Int) (ha : -1 ≤ a ∧ a ≤ 1) (hb : -1 ≤ b ∧ b ≤ 1) (hc : -1 ≤ c ∧ c ≤ 1)
    (hs : (a + b + c) % 2 = 0) : (a, b, c) = ((0, 0, 0) : V) ∨ ((a, b, c) : V) ∈ links := by
  have ha' : a = -1 ∨ a = 0 ∨ a = 1 := by omega
  have hb' : b = -1 ∨ b = 0 ∨ b = 1 := by omega
  have hc' : c = -1 ∨ c = 0 ∨ c = 1 := by omega
  rcases ha' with rfl | rfl | rfl <;> rcases hb' with rfl | rfl | rfl <;> rcases hc' with rfl | rfl | rfl <;>
    first | (revert hs; decide) | decide

/-- If a child of n is a link away from a child of m (both of even sum), then n = m or n is a link away from m. -/
theorem child_link {m n q q' l : V} (hm : evenSum m) (hn : evenSum n) (hq : q ∈ digits) (hq' : q' ∈ digits)
    (hl : l ∈ links) (h : add (five n) q' = add (add (five m) q) l) :
    n = m ∨ ∃ l' ∈ links, n = add m l' := by
  have dq := digits_small q hq
  have dq' := digits_small q' hq'
  have dl := links_small l hl
  simp only [add, five, Prod.mk.injEq] at h
  simp only [evenSum] at hm hn
  obtain ⟨h1, h2, h3⟩ := h
  rcases small_even (n.1 - m.1) (n.2.1 - m.2.1) (n.2.2 - m.2.2) (by omega) (by omega) (by omega) (by omega)
    with h0 | hL
  · left
    simp only [Prod.mk.injEq] at h0
    obtain ⟨e1, e2, e3⟩ := h0
    exact Prod.ext (by omega) (Prod.ext (by omega) (by omega))
  · right
    refine ⟨_, hL, ?_⟩
    exact Prod.ext (by simp only [add]; omega) (Prod.ext (by simp only [add]; omega) (by simp only [add]; omega))

/-! ## 3. Turning is clean -/

abbrev Sym := (Nat × Nat × Nat) × (Int × Int × Int)

/-- Which input coordinate goes to place `k` (0, 1, else 2). -/
def pAt (e : Sym) : Nat → Nat
  | 0 => e.1.1
  | 1 => e.1.2.1
  | _ => e.1.2.2

/-- The sign at place `k`. -/
def sAt (e : Sym) : Nat → Int
  | 0 => e.2.1
  | 1 => e.2.2.1
  | _ => e.2.2.2

/-- Turn by `f`, then by `e`, as one turn. -/
def comp (e f : Sym) : Sym :=
  ((pAt f e.1.1, pAt f e.1.2.1, pAt f e.1.2.2),
   (e.2.1 * sAt f e.1.1, e.2.2.1 * sAt f e.1.2.1, e.2.2.2 * sAt f e.1.2.2))

/-- The turn that changes nothing. -/
def idE : Sym := ((0, 1, 2), (1, 1, 1))

theorem coord_add (a b : V) (k : Nat) : coord (add a b) k = coord a k + coord b k := by
  match k with
  | 0 => rfl
  | 1 => rfl
  | _ + 2 => rfl

theorem coord_five (a : V) (k : Nat) : coord (five a) k = 5 * coord a k := by
  match k with
  | 0 => rfl
  | 1 => rfl
  | _ + 2 => rfl

theorem coord_symE (f : Sym) (v : V) (k : Nat) : coord (symE f v) k = sAt f k * coord v (pAt f k) := by
  match k with
  | 0 => rfl
  | 1 => rfl
  | _ + 2 => rfl

theorem symE_add (e : Sym) (a b : V) : symE e (add a b) = add (symE e a) (symE e b) := by
  show (e.2.1 * coord (add a b) e.1.1, e.2.2.1 * coord (add a b) e.1.2.1, e.2.2.2 * coord (add a b) e.1.2.2) = _
  simp only [coord_add]
  simp only [symE, add, Int.mul_add]

theorem symE_five (e : Sym) (a : V) : symE e (five a) = five (symE e a) := by
  show (e.2.1 * coord (five a) e.1.1, e.2.2.1 * coord (five a) e.1.2.1, e.2.2.2 * coord (five a) e.1.2.2) = _
  simp only [coord_five]
  simp only [symE, five, Int.mul_left_comm]

theorem symE_comp (e f : Sym) (v : V) : symE (comp e f) v = symE e (symE f v) := by
  show _ = (e.2.1 * coord (symE f v) e.1.1, e.2.2.1 * coord (symE f v) e.1.2.1,
    e.2.2.2 * coord (symE f v) e.1.2.2)
  simp only [coord_symE]
  simp only [symE, comp, Int.mul_assoc]

theorem symE_id (v : V) : symE idE v = v := by
  simp only [symE, idE, coord, Int.one_mul]

/-- A good turn: one-to-one, keeps the bend points, reaches every bend point and every link. -/
def Good (e : Sym) : Prop :=
  (∀ v w, symE e v = symE e w → v = w) ∧
  (∀ q ∈ digits, symE e q ∈ digits) ∧
  (∀ q ∈ digits, ∃ q₀ ∈ digits, symE e q₀ = q) ∧
  (∀ l ∈ links, ∃ l₀ ∈ links, symE e l₀ = l)

/-- The table turn number `g`. -/
def tab (g : Nat) : Sym := symTab.getD g ((0, 1, 2), (1, 1, 1))

theorem tab_inv : ∀ g < 48, ∃ h < 48, comp (tab h) (tab g) = idE := by decide

theorem tab_digits' : ∀ g < 48, ∀ q ∈ digits, ∃ q' ∈ digits, symE (tab g) q = q' := by decide

theorem tab_digits (g : Nat) (hg : g < 48) : ∀ q ∈ digits, symE (tab g) q ∈ digits := by
  intro q hq
  obtain ⟨q', hq', h⟩ := tab_digits' g hg q hq
  rw [h]; exact hq'


theorem tab_digits_onto : ∀ g < 48, ∀ q ∈ digits, ∃ q₀ ∈ digits, symE (tab g) q₀ = q := by decide

theorem tab_links_onto : ∀ g < 48, ∀ l ∈ links, ∃ l₀ ∈ links, symE (tab g) l₀ = l := by decide

theorem good_tab (g : Nat) (hg : g < 48) : Good (tab g) := by
  refine ⟨?_, tab_digits g hg, tab_digits_onto g hg, tab_links_onto g hg⟩
  intro v w h
  obtain ⟨h', _, hh⟩ := tab_inv g hg
  have hv := symE_comp (tab h') (tab g) v
  have hw := symE_comp (tab h') (tab g) w
  rw [hh, symE_id] at hv hw
  rw [hv, hw, h]

theorem good_comp {e f : Sym} (he : Good e) (hf : Good f) : Good (comp e f) := by
  obtain ⟨ie, de, oe, le⟩ := he
  obtain ⟨i_f, df, of, lf⟩ := hf
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v w h
    rw [symE_comp, symE_comp] at h
    exact i_f _ _ (ie _ _ h)
  · intro q hq
    rw [symE_comp]
    exact de _ (df _ hq)
  · intro q hq
    obtain ⟨q₁, hq₁, rfl⟩ := oe q hq
    obtain ⟨q₀, hq₀, rfl⟩ := of q₁ hq₁
    exact ⟨q₀, hq₀, symE_comp e f q₀⟩
  · intro l hl
    obtain ⟨l₁, hl₁, rfl⟩ := le l hl
    obtain ⟨l₀, hl₀, rfl⟩ := lf l₁ hl₁
    exact ⟨l₀, hl₀, symE_comp e f l₀⟩

/-! ## 4. Children follow a copy -/

/-- A copy of a list of pieces: turned by `e`, shifted by `t`. -/
def copy (e : Sym) (t : V) (R : List V) : List V := R.map (fun z => add (symE e z) t)

theorem mem_copy {e : Sym} {t : V} {R : List V} {y : V} : y ∈ copy e t R ↔ ∃ z ∈ R, y = add (symE e z) t := by
  simp only [copy, List.mem_map]
  constructor
  · rintro ⟨z, hz, rfl⟩; exact ⟨z, hz, rfl⟩
  · rintro ⟨z, hz, rfl⟩; exact ⟨z, hz, rfl⟩

theorem copy_length (e : Sym) (t : V) (R : List V) : (copy e t R).length = R.length := by
  simp [copy]

theorem add_comm' (a b : V) : add a b = add b a := by
  simp only [add]
  exact Prod.ext (Int.add_comm _ _) (Prod.ext (Int.add_comm _ _) (Int.add_comm _ _))

theorem add_assoc' (a b c : V) : add (add a b) c = add a (add b c) := by
  simp only [add]
  exact Prod.ext (Int.add_assoc _ _ _) (Prod.ext (Int.add_assoc _ _ _) (Int.add_assoc _ _ _))

theorem add_right_cancel' {a b t : V} (h : add a t = add b t) : a = b := by
  simp only [add, Prod.mk.injEq] at h
  exact Prod.ext (by omega) (Prod.ext (by omega) (by omega))

theorem five_add (a b : V) : five (add a b) = add (five a) (five b) := by
  simp only [five, add, Int.mul_add]

/-- A child of a piece of a copy lies in the same copy of the children, shifted by five times the shift. -/
theorem copy_child {e : Sym} (he : Good e) {t x q : V} {R : List V} (hx : x ∈ copy e t R) (hq : q ∈ digits) :
    add (five x) q ∈ copy e (five t) (children R) := by
  obtain ⟨z, hz, rfl⟩ := mem_copy.1 hx
  obtain ⟨q₀, hq₀, rfl⟩ := he.2.2.1 q hq
  apply mem_copy.2
  refine ⟨add (five z) q₀, mem_children.2 ⟨z, hz, q₀, hq₀, rfl⟩, ?_⟩
  rw [symE_add, symE_five, five_add, add_assoc', add_assoc', add_comm' (five t) (symE e q₀)]

/-- Every point of the copy of the children is a child of a point of the copy. -/
theorem child_copy {e : Sym} (he : Good e) {t w : V} {R : List V} (hw : w ∈ copy e (five t) (children R)) :
    ∃ x ∈ copy e t R, ∃ q ∈ digits, w = add (five x) q := by
  obtain ⟨y, hy, rfl⟩ := mem_copy.1 hw
  obtain ⟨z, hz, q₀, hq₀, rfl⟩ := mem_children.1 hy
  refine ⟨add (symE e z) t, mem_copy.2 ⟨z, hz, rfl⟩, symE e q₀, he.2.1 q₀ hq₀, ?_⟩
  rw [symE_add, symE_five, five_add, add_assoc', add_assoc', add_comm' (symE e q₀) (five t)]

/-! ## 5. B1′ carries over -/

theorem cert_ok : ∀ p ≤ 3, ∀ i < ngrp p, ((cert.getD p []).getD i dflt).1 ≤ 3 ∧
    ((cert.getD p []).getD i dflt).2.1 < 48 := by decide

/-- A copy of the children of parent `p` is covered by copies of its groups. -/
theorem copy_cover {p : Nat} (hp : p ≤ 3) {e : Sym} {t w : V} (hw : w ∈ copy e t (chData p)) :
    ∃ i < ngrp p, w ∈ copy e t (grpOf p i) := by
  obtain ⟨z, hz, rfl⟩ := mem_copy.1 hw
  obtain ⟨i, hi, _, hzi⟩ := cover p hp z hz
  exact ⟨i, hi, mem_copy.2 ⟨z, hzi, rfl⟩⟩

/-- A copy of a copied group is a copy of a shape: shape `s ≤ 3` turned by a good turn. -/
theorem copy_grp {p : Nat} (hp : p ≤ 3) {i : Nat} (hi : i < ngrp p) {e : Sym} (he : Good e) (t : V) :
    ∃ s ≤ 3, ∃ e', Good e' ∧ ∃ t', copy e t (grpOf p i) = copy e' t' (reps.getD s []) := by
  obtain ⟨hs, hg⟩ := cert_ok p hp i hi
  refine ⟨_, hs, comp e (tab ((cert.getD p []).getD i dflt).2.1), good_comp he (good_tab _ hg),
    add (symE e ((cert.getD p []).getD i dflt).2.2) t, ?_⟩
  simp only [copy, grpOf, img, List.map_map]
  apply List.map_congr_left
  intro z _
  simp only [Function.comp, symE_add, symE_comp, add_assoc', tab]

/-- No link leaves a copied group: if a link from a point of the group lands on a copied child, it stays. -/
theorem copy_closed {p : Nat} (hp : p ≤ 3) {i : Nat} (hi : i < ngrp p) {e : Sym} (he : Good e) {t y l : V}
    (hy : y ∈ copy e t (grpOf p i)) (hl : l ∈ links) (hyl : add y l ∈ copy e t (chData p)) :
    add y l ∈ copy e t (grpOf p i) := by
  obtain ⟨w, hw, rfl⟩ := mem_copy.1 hy
  obtain ⟨w', hw', hw'eq⟩ := mem_copy.1 hyl
  obtain ⟨l₀, hl₀, rfl⟩ := he.2.2.2 l hl
  have hinj : w' = add w l₀ := by
    apply he.1
    rw [symE_add]
    have h1 : add (add (symE e w) t) (symE e l₀) = add (add (symE e w) (symE e l₀)) t := by
      rw [add_assoc', add_assoc', add_comm' t]
    rw [h1] at hw'eq
    exact (add_right_cancel' hw'eq).symm
  have hin : add w l₀ ∈ grpOf p i := by
    apply closed p hp i hi w hw l₀ hl₀
    rw [← hinj]; exact hw'
  rw [hw'eq]
  exact mem_copy.2 ⟨w', by rw [hinj]; exact hin, rfl⟩

end BFormation.DustK
