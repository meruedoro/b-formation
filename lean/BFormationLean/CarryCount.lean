/-!
  The carry automata that count the distinct depth-n points of the B set at r = 1/3 and r = 1/4.
  (Construction first proposed by GPT, then checked by separate exact programs.)
  States: sets of possible integer differences between an input prefix and a smaller prefix;
  T a b = number of input digits taking state a to state b (accepting moves only).
  v 0 = all ones, v (n+1) = T v n; the count of distinct depth-n points is v n 0.

  Checked here by the kernel:
  * the counts at depths 1..5 equal the direct counts (24, 468, 8676, 157932, 2855124 at 1/3;
    24, 528, 11328, 241728, 5152128 at 1/4);
  * the vector identity v (n+2) = 25 v (n+1) - 126 v n at 1/3 (26 and 100 at 1/4) for EVERY n >= 1,
    from the identity at n = 1 and linearity of T.
  Not stated here (by hand): that the automaton's accepted words are
  exactly the lexicographically least words of the distinct points (the carry bound).
  Core Lean only; no Mathlib, no native_decide.
-/
namespace BFormation.Carry

namespace B3

/-- one step of the base-3 automaton (16 states) on a vector indexed by Nat -/
def mv (u : Nat → Int) : Nat → Int := fun i =>
  match i with
  | 0 => 6 * u 0 + 2 * u 1 + 2 * u 2 + 2 * u 3 + 2 * u 4 + 2 * u 5 + 2 * u 6 + 2 * u 7 + 2 * u 8 +
      2 * u 9
  | 1 => 4 * u 0 + 2 * u 1 + 2 * u 2 + 2 * u 3 + u 4 + u 5 + u 6 + u 7 + u 8 + u 9 + u 10 + u 11 +
      u 12 + u 13
  | 2 => 4 * u 0 + 2 * u 1 + 2 * u 2 + 2 * u 3 + u 4 + u 5 + u 6 + u 7 + u 8 + u 9 + u 10 + u 11
  | 3 => 3 * u 0 + 2 * u 1 + 2 * u 2 + 2 * u 3 + u 4 + u 5 + u 8 + 2 * u 12 + 2 * u 13
  | 4 => 4 * u 0 + u 1 + u 2 + u 3 + 2 * u 4 + 2 * u 5 + u 6 + u 7 + 2 * u 8 + u 9 + u 10 + u 11 +
      u 14 + u 15
  | 5 => 4 * u 0 + u 1 + u 2 + u 3 + 2 * u 4 + 2 * u 5 + u 6 + u 7 + 2 * u 8 + u 9 + u 10 + u 11
  | 6 => 4 * u 0 + u 1 + u 2 + u 3 + u 4 + u 5 + 2 * u 6 + 2 * u 7 + u 8 + 2 * u 9 + u 12 + u 13 +
      u 14 + u 15
  | 7 => 4 * u 0 + u 1 + u 2 + u 3 + u 4 + u 5 + 2 * u 6 + 2 * u 7 + u 8 + 2 * u 9 + u 12 + u 13
  | 8 => 3 * u 0 + u 1 + u 2 + u 3 + 2 * u 4 + 2 * u 5 + 2 * u 8 + 2 * u 14 + 2 * u 15
  | 9 => 3 * u 0 + u 1 + u 2 + u 3 + 2 * u 6 + 2 * u 7 + 2 * u 9 + 2 * u 14 + 2 * u 15
  | 10 => u 0 + u 6 + u 7 + u 9 + 4 * u 10 + 4 * u 11
  | 11 => u 0 + u 6 + u 7 + u 9 + 4 * u 10 + 4 * u 11
  | 12 => u 0 + u 4 + u 5 + u 8 + 4 * u 12 + 4 * u 13
  | 13 => u 0 + u 4 + u 5 + u 8 + 4 * u 12 + 4 * u 13
  | 14 => u 0 + u 1 + u 2 + u 3 + 4 * u 14 + 4 * u 15
  | 15 => u 0 + u 1 + u 2 + u 3 + 4 * u 14 + 4 * u 15
  | _ => 0

def ones : Nat → Int := fun i => if i < 16 then 1 else 0

def v : Nat → Nat → Int
  | 0 => ones
  | n + 1 => mv (v n)

def comb (x y z : Nat → Int) : Nat → Int := fun i => x i - 25 * y i + 126 * z i

theorem mv_comb (x y z : Nat → Int) : mv (comb x y z) = comb (mv x) (mv y) (mv z) := by
  funext i
  match i with
  | 0 => simp only [mv, comb]; omega
  | 1 => simp only [mv, comb]; omega
  | 2 => simp only [mv, comb]; omega
  | 3 => simp only [mv, comb]; omega
  | 4 => simp only [mv, comb]; omega
  | 5 => simp only [mv, comb]; omega
  | 6 => simp only [mv, comb]; omega
  | 7 => simp only [mv, comb]; omega
  | 8 => simp only [mv, comb]; omega
  | 9 => simp only [mv, comb]; omega
  | 10 => simp only [mv, comb]; omega
  | 11 => simp only [mv, comb]; omega
  | 12 => simp only [mv, comb]; omega
  | 13 => simp only [mv, comb]; omega
  | 14 => simp only [mv, comb]; omega
  | 15 => simp only [mv, comb]; omega
  | _ + 16 => simp only [mv, comb]; omega

theorem mv_zero : mv (fun _ => 0) = fun _ => 0 := by
  funext i
  match i with
  | 0 => simp only [mv]; omega
  | 1 => simp only [mv]; omega
  | 2 => simp only [mv]; omega
  | 3 => simp only [mv]; omega
  | 4 => simp only [mv]; omega
  | 5 => simp only [mv]; omega
  | 6 => simp only [mv]; omega
  | 7 => simp only [mv]; omega
  | 8 => simp only [mv]; omega
  | 9 => simp only [mv]; omega
  | 10 => simp only [mv]; omega
  | 11 => simp only [mv]; omega
  | 12 => simp only [mv]; omega
  | 13 => simp only [mv]; omega
  | 14 => simp only [mv]; omega
  | 15 => simp only [mv]; omega
  | _ + 16 => simp only [mv]

/-- the defect d n = v (n+2) - A v (n+1) + B v n -/
def d (n : Nat) : Nat → Int := comb (v (n + 2)) (v (n + 1)) (v n)

theorem d_succ (n : Nat) : d (n + 1) = mv (d n) := by
  simp only [d]
  rw [mv_comb]
  rfl

theorem d_one : d 1 = fun _ => 0 := by
  funext i
  match i with
  | 0 => decide +kernel
  | 1 => decide +kernel
  | 2 => decide +kernel
  | 3 => decide +kernel
  | 4 => decide +kernel
  | 5 => decide +kernel
  | 6 => decide +kernel
  | 7 => decide +kernel
  | 8 => decide +kernel
  | 9 => decide +kernel
  | 10 => decide +kernel
  | 11 => decide +kernel
  | 12 => decide +kernel
  | 13 => decide +kernel
  | 14 => decide +kernel
  | 15 => decide +kernel
  | _ + 16 => simp [d, comb, v, mv]

theorem d_zero_of_pos (n : Nat) : d (n + 1) = fun _ => 0 := by
  induction n with
  | zero => exact d_one
  | succ k ih => rw [d_succ, ih, mv_zero]

/-- the recurrence holds at every depth: v (n+3) = 25 v (n+2) - 126 v (n+1), all components -/
theorem recurrence (n i : Nat) : v (n + 3) i = 25 * v (n + 2) i - 126 * v (n + 1) i := by
  have h : v (n + 3) i - 25 * v (n + 2) i + 126 * v (n + 1) i = 0 := congrFun (d_zero_of_pos n) i
  omega

/-- the counts at depths 1..5 -/
theorem counts :
    v 1 0 = 24 ∧ v 2 0 = 468 ∧ v 3 0 = 8676 ∧ v 4 0 = 157932 ∧ v 5 0 = 2855124 := by
  decide +kernel

end B3

namespace B4

/-- one step of the base-4 automaton (62 states) on a vector indexed by Nat -/
def mv (u : Nat → Int) : Nat → Int := fun i =>
  match i with
  | 0 => 6 * u 0 + 2 * u 1 + 2 * u 2 + 2 * u 3 + 2 * u 4 + 2 * u 5 + 2 * u 6 + 2 * u 7 + 2 * u 8 +
      2 * u 9
  | 1 => 4 * u 0 + 2 * u 1 + 2 * u 2 + 2 * u 3 + 2 * u 4 + u 5 + u 6 + 2 * u 7 + u 8 + u 9 + u 10 +
      u 11 + u 12 + u 13
  | 2 => 4 * u 0 + 2 * u 1 + 2 * u 2 + 2 * u 3 + u 4 + 2 * u 5 + u 6 + 2 * u 7 + u 8 + u 9 + u 14 +
      u 15 + u 16 + u 17
  | 3 => 3 * u 0 + 2 * u 1 + 2 * u 2 + 2 * u 3 + u 4 + u 5 + 2 * u 7 + u 8 + u 11 + u 13 + u 15 +
      u 17 + u 18 + u 19
  | 4 => 4 * u 0 + 2 * u 1 + u 2 + u 3 + 2 * u 4 + 2 * u 5 + u 6 + u 7 + 2 * u 8 + 2 * u 9 + u 20 +
      u 21 + u 22 + u 23
  | 5 => 4 * u 0 + u 1 + 2 * u 2 + u 3 + 2 * u 4 + 2 * u 5 + u 6 + u 7 + 2 * u 8 + 2 * u 9 + u 24 +
      u 25 + u 26 + u 27
  | 6 => 5 * u 0 + u 1 + u 2 + u 3 + u 4 + u 5 + 2 * u 6 + 2 * u 7 + 2 * u 8 + 2 * u 9 + u 22 +
      u 26 + u 28 + u 29
  | 7 => 4 * u 0 + u 1 + u 2 + 2 * u 3 + u 4 + u 5 + 2 * u 6 + 2 * u 7 + 2 * u 8 + 2 * u 9 + u 23 +
      u 27 + u 30 + u 31
  | 8 => 3 * u 0 + u 1 + u 2 + u 3 + 2 * u 4 + 2 * u 5 + 2 * u 8 + 2 * u 9 + u 19 + u 22 + u 23 +
      u 26 + u 27 + u 32
  | 9 => 3 * u 0 + u 1 + u 2 + u 3 + 2 * u 6 + 2 * u 7 + 2 * u 8 + 2 * u 9 + u 22 + u 23 + u 26 +
      u 27 + u 33 + u 34
  | 10 => 3 * u 0 + 2 * u 1 + u 2 + u 3 + 2 * u 4 + u 5 + u 6 + u 7 + u 8 + u 9 + u 10 + u 11 +
      u 12 + u 35 + u 36 + u 37
  | 11 => 3 * u 0 + u 1 + u 2 + 2 * u 3 + u 4 + u 5 + u 6 + 2 * u 7 + u 8 + u 9 + u 10 + 2 * u 11 +
      u 13 + u 15 + u 38
  | 12 => 2 * u 0 + u 1 + u 2 + u 3 + 2 * u 4 + u 5 + u 8 + u 9 + u 10 + u 12 + u 13 + u 19 + u 23 +
      u 26 + u 27 + u 32
  | 13 => 2 * u 0 + u 1 + u 2 + u 3 + u 6 + 2 * u 7 + u 8 + u 9 + u 11 + u 12 + u 13 + u 22 + u 23 +
      u 26 + u 33 + u 34
  | 14 => 3 * u 0 + u 1 + 2 * u 2 + u 3 + u 4 + 2 * u 5 + u 6 + u 7 + u 8 + u 9 + u 14 + u 15 +
      u 16 + u 39 + u 40 + u 41
  | 15 => 3 * u 0 + u 1 + u 2 + 2 * u 3 + u 4 + u 5 + u 6 + 2 * u 7 + u 8 + u 9 + u 11 + u 14 +
      2 * u 15 + u 17 + u 42
  | 16 => 2 * u 0 + u 1 + u 2 + u 3 + u 4 + 2 * u 5 + u 8 + u 9 + u 14 + u 16 + u 17 + u 19 + u 22 +
      u 23 + u 27 + u 32
  | 17 => 2 * u 0 + u 1 + u 2 + u 3 + u 6 + 2 * u 7 + u 8 + u 9 + u 15 + u 16 + u 17 + u 22 + u 26 +
      u 27 + u 33 + u 34
  | 18 => 2 * u 0 + u 1 + u 2 + u 3 + u 4 + u 5 + u 8 + u 11 + u 15 + 2 * u 18 + u 19 + u 35 +
      u 39 + u 43
  | 19 => 2 * u 0 + u 1 + u 2 + u 3 + u 4 + u 5 + u 8 + u 13 + u 17 + u 18 + 2 * u 19 + u 23 +
      u 27 + u 32
  | 20 => 3 * u 0 + 2 * u 1 + u 2 + u 3 + 2 * u 4 + u 5 + u 6 + u 7 + u 8 + u 9 + u 20 + u 21 +
      u 22 + u 36 + u 44 + u 45
  | 21 => 2 * u 0 + 2 * u 1 + u 2 + u 3 + u 4 + u 5 + u 7 + u 8 + u 13 + u 15 + u 17 + u 18 + u 19 +
      u 20 + u 21 + u 23
  | 22 => 3 * u 0 + u 1 + u 2 + u 3 + u 4 + u 5 + u 6 + u 7 + 2 * u 8 + 2 * u 9 + u 20 + 2 * u 22 +
      u 23 + u 26 + u 28
  | 23 => 3 * u 0 + u 1 + u 2 + u 3 + u 4 + u 5 + u 6 + u 7 + 2 * u 8 + 2 * u 9 + u 21 + u 22 +
      2 * u 23 + u 27 + u 30
  | 24 => 3 * u 0 + u 1 + 2 * u 2 + u 3 + u 4 + 2 * u 5 + u 6 + u 7 + u 8 + u 9 + u 24 + u 25 +
      u 26 + u 40 + u 46 + u 47
  | 25 => 2 * u 0 + u 1 + 2 * u 2 + u 3 + u 4 + u 5 + u 7 + u 8 + u 11 + u 13 + u 17 + u 18 + u 19 +
      u 24 + u 25 + u 27
  | 26 => 3 * u 0 + u 1 + u 2 + u 3 + u 4 + u 5 + u 6 + u 7 + 2 * u 8 + 2 * u 9 + u 22 + u 24 +
      2 * u 26 + u 27 + u 29
  | 27 => 3 * u 0 + u 1 + u 2 + u 3 + u 4 + u 5 + u 6 + u 7 + 2 * u 8 + 2 * u 9 + u 23 + u 25 +
      u 26 + 2 * u 27 + u 31
  | 28 => 3 * u 0 + u 1 + u 2 + u 3 + u 4 + u 6 + u 7 + u 9 + u 10 + u 12 + u 22 + u 28 + u 29 +
      u 33 + u 45 + u 48
  | 29 => 3 * u 0 + u 1 + u 2 + u 3 + u 5 + u 6 + u 7 + u 9 + u 14 + u 16 + u 26 + u 28 + u 29 +
      u 34 + u 47 + u 49
  | 30 => 3 * u 0 + u 1 + u 2 + 2 * u 3 + u 4 + u 5 + u 6 + 2 * u 7 + u 8 + u 9 + u 11 + u 12 +
      u 13 + u 23 + u 30 + u 31
  | 31 => 3 * u 0 + u 1 + u 2 + 2 * u 3 + u 4 + u 5 + u 6 + 2 * u 7 + u 8 + u 9 + u 15 + u 16 +
      u 17 + u 27 + u 30 + u 31
  | 32 => 2 * u 0 + u 1 + u 2 + u 3 + u 4 + u 5 + u 8 + u 19 + u 22 + u 26 + 2 * u 32 + u 43 +
      u 44 + u 46
  | 33 => 2 * u 0 + u 1 + u 2 + u 3 + u 6 + u 7 + u 9 + u 12 + u 22 + u 23 + 2 * u 33 + u 34 +
      u 45 + u 48
  | 34 => 2 * u 0 + u 1 + u 2 + u 3 + u 6 + u 7 + u 9 + u 16 + u 26 + u 27 + u 33 + 2 * u 34 +
      u 47 + u 49
  | 35 => 3 * u 0 + u 3 + u 4 + u 5 + u 6 + u 7 + u 8 + u 9 + u 11 + u 30 + u 31 + u 35 + u 37 +
      u 50 + u 51 + u 52
  | 36 => 3 * u 0 + 2 * u 1 + u 2 + u 3 + 2 * u 4 + u 5 + u 6 + u 7 + u 8 + u 9 + 2 * u 36 + u 37 +
      u 45 + u 52 + u 53
  | 37 => 2 * u 0 + 2 * u 1 + u 2 + u 3 + u 4 + u 5 + u 7 + u 8 + u 11 + u 15 + u 17 + u 18 + u 19 +
      u 35 + u 36 + u 37
  | 38 => 3 * u 0 + u 1 + u 4 + u 5 + u 6 + u 7 + u 8 + u 9 + u 11 + u 20 + u 21 + u 37 + u 38 +
      u 42 + u 50 + u 54
  | 39 => 3 * u 0 + u 3 + u 4 + u 5 + u 6 + u 7 + u 8 + u 9 + u 15 + u 30 + u 31 + u 39 + u 41 +
      u 50 + u 51 + u 55
  | 40 => 3 * u 0 + u 1 + 2 * u 2 + u 3 + u 4 + 2 * u 5 + u 6 + u 7 + u 8 + u 9 + 2 * u 40 + u 41 +
      u 47 + u 55 + u 56
  | 41 => 2 * u 0 + u 1 + 2 * u 2 + u 3 + u 4 + u 5 + u 7 + u 8 + u 11 + u 13 + u 15 + u 18 + u 19 +
      u 39 + u 40 + u 41
  | 42 => 3 * u 0 + u 2 + u 4 + u 5 + u 6 + u 7 + u 8 + u 9 + u 15 + u 24 + u 25 + u 38 + u 41 +
      u 42 + u 51 + u 57
  | 43 => 2 * u 0 + u 1 + u 2 + u 3 + u 4 + u 5 + u 8 + u 18 + u 32 + 2 * u 43 + u 52 + u 53 +
      u 55 + u 56
  | 44 => 2 * u 0 + u 1 + u 2 + u 3 + 2 * u 6 + u 7 + u 8 + u 9 + u 22 + u 23 + u 27 + u 33 + u 34 +
      u 44 + u 45 + u 53
  | 45 => 2 * u 0 + u 1 + u 2 + u 3 + 2 * u 4 + u 5 + u 8 + u 9 + u 19 + u 22 + u 26 + u 27 + u 32 +
      u 36 + u 44 + u 45
  | 46 => 2 * u 0 + u 1 + u 2 + u 3 + 2 * u 6 + u 7 + u 8 + u 9 + u 23 + u 26 + u 27 + u 33 + u 34 +
      u 46 + u 47 + u 56
  | 47 => 2 * u 0 + u 1 + u 2 + u 3 + u 4 + 2 * u 5 + u 8 + u 9 + u 19 + u 22 + u 23 + u 26 + u 32 +
      u 40 + u 46 + u 47
  | 48 => 2 * u 0 + u 1 + u 2 + u 3 + u 6 + u 7 + u 9 + u 10 + u 33 + u 36 + u 38 + 2 * u 48 +
      u 49 + u 58
  | 49 => 2 * u 0 + u 1 + u 2 + u 3 + u 6 + u 7 + u 9 + u 14 + u 34 + u 40 + u 42 + u 48 +
      2 * u 49 + u 59
  | 50 => 2 * u 0 + u 4 + u 5 + u 6 + u 7 + u 8 + u 9 + u 11 + u 21 + u 30 + u 37 + 2 * u 50 +
      u 51 + u 54
  | 51 => 2 * u 0 + u 4 + u 5 + u 6 + u 7 + u 8 + u 9 + u 15 + u 25 + u 31 + u 41 + u 50 +
      2 * u 51 + u 57
  | 52 => 4 * u 0 + u 4 + u 5 + u 6 + u 7 + u 8 + u 9 + u 28 + u 29 + u 35 + u 36 + u 52 + u 54 +
      u 57 + u 60
  | 53 => 4 * u 0 + u 1 + u 2 + u 3 + u 4 + u 5 + 2 * u 6 + u 7 + u 8 + u 9 + u 36 + u 44 + u 53 +
      u 58 + u 60 + u 61
  | 54 => 2 * u 0 + u 4 + u 5 + u 6 + u 7 + u 8 + u 9 + u 20 + u 28 + u 36 + u 50 + 2 * u 54 +
      u 57 + u 60
  | 55 => 4 * u 0 + u 4 + u 5 + u 6 + u 7 + u 8 + u 9 + u 28 + u 29 + u 39 + u 40 + u 54 + u 55 +
      u 57 + u 61
  | 56 => 4 * u 0 + u 1 + u 2 + u 3 + u 4 + u 5 + 2 * u 6 + u 7 + u 8 + u 9 + u 40 + u 46 + u 56 +
      u 59 + u 60 + u 61
  | 57 => 2 * u 0 + u 4 + u 5 + u 6 + u 7 + u 8 + u 9 + u 24 + u 29 + u 40 + u 51 + u 54 +
      2 * u 57 + u 61
  | 58 => 3 * u 0 + u 1 + u 4 + u 5 + u 6 + u 7 + u 8 + u 9 + u 20 + u 21 + u 36 + u 50 + u 54 +
      u 58 + u 59 + u 60
  | 59 => 3 * u 0 + u 2 + u 4 + u 5 + u 6 + u 7 + u 8 + u 9 + u 24 + u 25 + u 40 + u 51 + u 57 +
      u 58 + u 59 + u 61
  | 60 => 3 * u 0 + u 1 + u 2 + u 3 + u 4 + u 6 + u 7 + u 9 + u 10 + u 12 + u 33 + u 36 + u 48 +
      u 58 + u 60 + u 61
  | 61 => 3 * u 0 + u 1 + u 2 + u 3 + u 5 + u 6 + u 7 + u 9 + u 14 + u 16 + u 34 + u 40 + u 49 +
      u 59 + u 60 + u 61
  | _ => 0

def ones : Nat → Int := fun i => if i < 62 then 1 else 0

def v : Nat → Nat → Int
  | 0 => ones
  | n + 1 => mv (v n)

def comb (x y z : Nat → Int) : Nat → Int := fun i => x i - 26 * y i + 100 * z i

theorem mv_comb (x y z : Nat → Int) : mv (comb x y z) = comb (mv x) (mv y) (mv z) := by
  funext i
  match i with
  | 0 => simp only [mv, comb]; omega
  | 1 => simp only [mv, comb]; omega
  | 2 => simp only [mv, comb]; omega
  | 3 => simp only [mv, comb]; omega
  | 4 => simp only [mv, comb]; omega
  | 5 => simp only [mv, comb]; omega
  | 6 => simp only [mv, comb]; omega
  | 7 => simp only [mv, comb]; omega
  | 8 => simp only [mv, comb]; omega
  | 9 => simp only [mv, comb]; omega
  | 10 => simp only [mv, comb]; omega
  | 11 => simp only [mv, comb]; omega
  | 12 => simp only [mv, comb]; omega
  | 13 => simp only [mv, comb]; omega
  | 14 => simp only [mv, comb]; omega
  | 15 => simp only [mv, comb]; omega
  | 16 => simp only [mv, comb]; omega
  | 17 => simp only [mv, comb]; omega
  | 18 => simp only [mv, comb]; omega
  | 19 => simp only [mv, comb]; omega
  | 20 => simp only [mv, comb]; omega
  | 21 => simp only [mv, comb]; omega
  | 22 => simp only [mv, comb]; omega
  | 23 => simp only [mv, comb]; omega
  | 24 => simp only [mv, comb]; omega
  | 25 => simp only [mv, comb]; omega
  | 26 => simp only [mv, comb]; omega
  | 27 => simp only [mv, comb]; omega
  | 28 => simp only [mv, comb]; omega
  | 29 => simp only [mv, comb]; omega
  | 30 => simp only [mv, comb]; omega
  | 31 => simp only [mv, comb]; omega
  | 32 => simp only [mv, comb]; omega
  | 33 => simp only [mv, comb]; omega
  | 34 => simp only [mv, comb]; omega
  | 35 => simp only [mv, comb]; omega
  | 36 => simp only [mv, comb]; omega
  | 37 => simp only [mv, comb]; omega
  | 38 => simp only [mv, comb]; omega
  | 39 => simp only [mv, comb]; omega
  | 40 => simp only [mv, comb]; omega
  | 41 => simp only [mv, comb]; omega
  | 42 => simp only [mv, comb]; omega
  | 43 => simp only [mv, comb]; omega
  | 44 => simp only [mv, comb]; omega
  | 45 => simp only [mv, comb]; omega
  | 46 => simp only [mv, comb]; omega
  | 47 => simp only [mv, comb]; omega
  | 48 => simp only [mv, comb]; omega
  | 49 => simp only [mv, comb]; omega
  | 50 => simp only [mv, comb]; omega
  | 51 => simp only [mv, comb]; omega
  | 52 => simp only [mv, comb]; omega
  | 53 => simp only [mv, comb]; omega
  | 54 => simp only [mv, comb]; omega
  | 55 => simp only [mv, comb]; omega
  | 56 => simp only [mv, comb]; omega
  | 57 => simp only [mv, comb]; omega
  | 58 => simp only [mv, comb]; omega
  | 59 => simp only [mv, comb]; omega
  | 60 => simp only [mv, comb]; omega
  | 61 => simp only [mv, comb]; omega
  | _ + 62 => simp only [mv, comb]; omega

theorem mv_zero : mv (fun _ => 0) = fun _ => 0 := by
  funext i
  match i with
  | 0 => simp only [mv]; omega
  | 1 => simp only [mv]; omega
  | 2 => simp only [mv]; omega
  | 3 => simp only [mv]; omega
  | 4 => simp only [mv]; omega
  | 5 => simp only [mv]; omega
  | 6 => simp only [mv]; omega
  | 7 => simp only [mv]; omega
  | 8 => simp only [mv]; omega
  | 9 => simp only [mv]; omega
  | 10 => simp only [mv]; omega
  | 11 => simp only [mv]; omega
  | 12 => simp only [mv]; omega
  | 13 => simp only [mv]; omega
  | 14 => simp only [mv]; omega
  | 15 => simp only [mv]; omega
  | 16 => simp only [mv]; omega
  | 17 => simp only [mv]; omega
  | 18 => simp only [mv]; omega
  | 19 => simp only [mv]; omega
  | 20 => simp only [mv]; omega
  | 21 => simp only [mv]; omega
  | 22 => simp only [mv]; omega
  | 23 => simp only [mv]; omega
  | 24 => simp only [mv]; omega
  | 25 => simp only [mv]; omega
  | 26 => simp only [mv]; omega
  | 27 => simp only [mv]; omega
  | 28 => simp only [mv]; omega
  | 29 => simp only [mv]; omega
  | 30 => simp only [mv]; omega
  | 31 => simp only [mv]; omega
  | 32 => simp only [mv]; omega
  | 33 => simp only [mv]; omega
  | 34 => simp only [mv]; omega
  | 35 => simp only [mv]; omega
  | 36 => simp only [mv]; omega
  | 37 => simp only [mv]; omega
  | 38 => simp only [mv]; omega
  | 39 => simp only [mv]; omega
  | 40 => simp only [mv]; omega
  | 41 => simp only [mv]; omega
  | 42 => simp only [mv]; omega
  | 43 => simp only [mv]; omega
  | 44 => simp only [mv]; omega
  | 45 => simp only [mv]; omega
  | 46 => simp only [mv]; omega
  | 47 => simp only [mv]; omega
  | 48 => simp only [mv]; omega
  | 49 => simp only [mv]; omega
  | 50 => simp only [mv]; omega
  | 51 => simp only [mv]; omega
  | 52 => simp only [mv]; omega
  | 53 => simp only [mv]; omega
  | 54 => simp only [mv]; omega
  | 55 => simp only [mv]; omega
  | 56 => simp only [mv]; omega
  | 57 => simp only [mv]; omega
  | 58 => simp only [mv]; omega
  | 59 => simp only [mv]; omega
  | 60 => simp only [mv]; omega
  | 61 => simp only [mv]; omega
  | _ + 62 => simp only [mv]

/-- the defect d n = v (n+2) - A v (n+1) + B v n -/
def d (n : Nat) : Nat → Int := comb (v (n + 2)) (v (n + 1)) (v n)

theorem d_succ (n : Nat) : d (n + 1) = mv (d n) := by
  simp only [d]
  rw [mv_comb]
  rfl

theorem d_one : d 1 = fun _ => 0 := by
  funext i
  match i with
  | 0 => decide +kernel
  | 1 => decide +kernel
  | 2 => decide +kernel
  | 3 => decide +kernel
  | 4 => decide +kernel
  | 5 => decide +kernel
  | 6 => decide +kernel
  | 7 => decide +kernel
  | 8 => decide +kernel
  | 9 => decide +kernel
  | 10 => decide +kernel
  | 11 => decide +kernel
  | 12 => decide +kernel
  | 13 => decide +kernel
  | 14 => decide +kernel
  | 15 => decide +kernel
  | 16 => decide +kernel
  | 17 => decide +kernel
  | 18 => decide +kernel
  | 19 => decide +kernel
  | 20 => decide +kernel
  | 21 => decide +kernel
  | 22 => decide +kernel
  | 23 => decide +kernel
  | 24 => decide +kernel
  | 25 => decide +kernel
  | 26 => decide +kernel
  | 27 => decide +kernel
  | 28 => decide +kernel
  | 29 => decide +kernel
  | 30 => decide +kernel
  | 31 => decide +kernel
  | 32 => decide +kernel
  | 33 => decide +kernel
  | 34 => decide +kernel
  | 35 => decide +kernel
  | 36 => decide +kernel
  | 37 => decide +kernel
  | 38 => decide +kernel
  | 39 => decide +kernel
  | 40 => decide +kernel
  | 41 => decide +kernel
  | 42 => decide +kernel
  | 43 => decide +kernel
  | 44 => decide +kernel
  | 45 => decide +kernel
  | 46 => decide +kernel
  | 47 => decide +kernel
  | 48 => decide +kernel
  | 49 => decide +kernel
  | 50 => decide +kernel
  | 51 => decide +kernel
  | 52 => decide +kernel
  | 53 => decide +kernel
  | 54 => decide +kernel
  | 55 => decide +kernel
  | 56 => decide +kernel
  | 57 => decide +kernel
  | 58 => decide +kernel
  | 59 => decide +kernel
  | 60 => decide +kernel
  | 61 => decide +kernel
  | _ + 62 => simp [d, comb, v, mv]

theorem d_zero_of_pos (n : Nat) : d (n + 1) = fun _ => 0 := by
  induction n with
  | zero => exact d_one
  | succ k ih => rw [d_succ, ih, mv_zero]

/-- the recurrence holds at every depth: v (n+3) = 26 v (n+2) - 100 v (n+1), all components -/
theorem recurrence (n i : Nat) : v (n + 3) i = 26 * v (n + 2) i - 100 * v (n + 1) i := by
  have h : v (n + 3) i - 26 * v (n + 2) i + 100 * v (n + 1) i = 0 := congrFun (d_zero_of_pos n) i
  omega

/-- the counts at depths 1..5 -/
theorem counts :
    v 1 0 = 24 ∧ v 2 0 = 528 ∧ v 3 0 = 11328 ∧ v 4 0 = 241728 ∧ v 5 0 = 5152128 := by
  decide +kernel

end B4

end BFormation.Carry
