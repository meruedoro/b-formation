import BFormationLean.DustLemmas

/-!
# Dust at r = 1/5, stage B3: the induction

At every depth k, every piece lies in a turned and shifted copy of one of the four shapes, and no link leaves
that copy among the pieces of depth k (`inv_all`). So every group of pieces joined by chains of links lies
inside a set of at most 16 pieces (`dust`): the linked groups never grow past 16, at any depth.
-/

namespace BFormation.DustK

/-- Chains of links among the pieces of depth k, starting at x. -/
inductive Reach (k : Nat) (x : V) : V → Prop
  | refl : Reach k x x
  | step {y l : V} : Reach k x y → l ∈ links → add y l ∈ pos k → Reach k x (add y l)

/-- The invariant at depth k: x lies in a copy of a shape that sits among the depth-k pieces and that no link
leaves. -/
def Inv (k : Nat) (x : V) : Prop :=
  ∃ s ≤ 3, ∃ e, Good e ∧ ∃ t, x ∈ copy e t (reps.getD s []) ∧
    (∀ y ∈ copy e t (reps.getD s []), y ∈ pos k) ∧
    (∀ y ∈ copy e t (reps.getD s []), ∀ l ∈ links, add y l ∈ pos k → add y l ∈ copy e t (reps.getD s []))

theorem reps_length : ∀ s ≤ 3, (reps.getD s []).length ≤ 16 := by decide

theorem root_copy : copy (tab 0) (0, 0, 0) (reps.getD 0 []) = pos 0 := by decide

theorem inv_zero : ∀ x ∈ pos 0, Inv 0 x := by
  intro x hx
  refine ⟨0, by decide, tab 0, good_tab 0 (by decide), (0, 0, 0), ?_, ?_, ?_⟩
  · rw [root_copy]; exact hx
  · intro y hy; rw [root_copy] at hy; exact hy
  · intro y _ l _ hyl; rw [root_copy]; exact hyl

theorem inv_succ (k : Nat) (ih : ∀ x ∈ pos k, Inv k x) : ∀ x ∈ pos (k + 1), Inv (k + 1) x := by
  intro x' hx'
  obtain ⟨x, hx, q, hq, rfl⟩ := mem_children.1 hx'
  obtain ⟨s, hs, e, he, t, hxG, hGsub, hGcl⟩ := ih x hx
  have hch := chData_eq s hs
  have h1 : add (five x) q ∈ copy e (five t) (chData s) := by
    rw [← hch]; exact copy_child he hxG hq
  obtain ⟨i, hi, hxi⟩ := copy_cover hs h1
  obtain ⟨s', hs', e', he', t', hG'⟩ := copy_grp hs hi he (five t)
  -- every point of the copied group is a copied child
  have hsub : ∀ y ∈ copy e (five t) (grpOf s i), y ∈ copy e (five t) (children (reps.getD s [])) := by
    intro y hy
    obtain ⟨w, hw, rfl⟩ := mem_copy.1 hy
    rw [hch]
    exact mem_copy.2 ⟨w, img_sub s hs i hi w hw, rfl⟩
  refine ⟨s', hs', e', he', t', ?_, ?_, ?_⟩
  · rw [← hG']; exact hxi
  · intro y hy
    rw [← hG'] at hy
    obtain ⟨x₁, hx₁, q₁, hq₁, rfl⟩ := child_copy he (hsub y hy)
    exact mem_children.2 ⟨x₁, hGsub x₁ hx₁, q₁, hq₁, rfl⟩
  · intro y hy l hl hyl
    rw [← hG'] at hy ⊢
    obtain ⟨x₁, hx₁, q₁, hq₁, rfl⟩ := child_copy he (hsub y hy)
    obtain ⟨u, hu, q', hq', hueq⟩ := mem_children.1 hyl
    have hx₁k := hGsub x₁ hx₁
    have huG : u ∈ copy e t (reps.getD s []) := by
      rcases child_link (pos_even k x₁ hx₁k) (pos_even k u hu) hq₁ hq' hl hueq.symm with h | ⟨l', hl', h⟩
      · rw [h]; exact hx₁
      · rw [h] at hu ⊢; exact hGcl x₁ hx₁ l' hl' hu
    have hin : add (add (five x₁) q₁) l ∈ copy e (five t) (chData s) := by
      rw [hueq, ← hch]; exact copy_child he huG hq'
    exact copy_closed hs hi he hy hl hin

theorem inv_all : ∀ k, ∀ x ∈ pos k, Inv k x := by
  intro k
  induction k with
  | zero => exact inv_zero
  | succ k ih => exact inv_succ k ih

/-- **Dust.** At every depth, every group of pieces joined by chains of links lies inside a set of at most 16
pieces. -/
theorem dust : ∀ k, ∀ x ∈ pos k, ∃ T : List V, T.length ≤ 16 ∧ ∀ y, Reach k x y → y ∈ T := by
  intro k x hx
  obtain ⟨s, hs, e, _, t, hxG, _, hGcl⟩ := inv_all k x hx
  refine ⟨copy e t (reps.getD s []), ?_, ?_⟩
  · rw [copy_length]; exact reps_length s hs
  · intro y hy
    induction hy with
    | refl => exact hxG
    | step _ hl hyl ih => exact hGcl _ ih _ hl hyl

end BFormation.DustK
