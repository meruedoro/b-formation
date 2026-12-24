# The proofs in Lean

24 files, about 90 headline theorems. No `sorry`, no `native_decide`; finite facts are checked by Lean's kernel.

## Check it yourself

Needs [elan](https://github.com/leanprover/elan), Lean's installer. From this folder:

```
lake exe cache get     # ready-built Mathlib, a large download
lake build
lake env lean Audit.lean
```

`Audit.lean` prints the statement and the axioms of 93 selected theorems, those named below. The only axioms allowed are Lean's three
standard ones: `propext`, `Classical.choice`, `Quot.sound`. The `lean` workflow of this repo runs the same steps.

## What is proven, and what is not

The last column matters: it names what Lean does **not** check. Coordinates are doubled throughout, so the 24 points
are the signed arrangements of (3, 1, 0). "By hand" means a written argument that is not part of this repo.

| Result | File | Declarations | Statement in words | Taken as given (by hand) |
|---|---|---|---|---|
| Mod-5 digits | `Check` | `digits_mod_five`, `digits_distinct_mod_five` | −3, −1, 0, 1, 3 leave the remainders 2, 4, 0, 1, 3 mod 5, all different | — |
| Exact decoding at r = 1/5 | `Decode` | `res_injective`, `decode_pos`, `pos_injective` | The 24 doubled bend points differ mod 5; for every finite address, reading the integer position Σ 5^(k−i)·P(q_i) back digit by digit returns its positions; equal depth and equal position give equal addresses | The scaling from the point at r = 1/5 to the integer position (times 2·5^(k−1) at depth k); the depth is known; from positions to shot numbers one needs the tour |
| Distinct points up to 1/5 | `Threshold` | `threshold` | For 0 < r ≤ 1/5 and every depth, two addresses of the same length with the same point are equal | Sharpness: see the short proof in `checks/README.md` |
| Axis counts mod 3 | `AxisMod3` | `spine_step`, `spine_sum`, `axis_counts_mod3` | In every closed tour through all 24 positions by quarter turns (any order, rule or not), the three axis counts are equal mod 3 | — |
| Closing step | `Join` | `prop6`, `drawn_join`, `drawn_join_no_check` | The axis of t₂₄⁻¹·t₁·t₂₄ differs from a₂₄ exactly when a₂₄ ≠ a₁ (given a₂₃ ≠ a₂₄). With the closing turn skipped: if a₂₃ ≠ a₂₄ and a₂₄ ≠ a₁, turn 23 and the next world's first turn are about different axes exactly when a₂₃ = a₁; if a₂₄ = a₁ and a₂₃ ≠ a₁, always | That the next world's first turn, seen in the room, is t₂₄⁻¹·t₁·t₂₄ |
| No shared address number | `Contact`, `JoinCarry` | `tail_diff_mul_four`, `tail_ne`, `no_quarter_turn_between_tails`, `meeting_tails_not_quarter_turn`; `join_gap`, `join_apart` | For different first positions: meeting constant tails differ by a nonzero multiple of 4, never one quarter turn apart; if the first positions differ in a coordinate, the second ones are equal and n more follow on both sides, the two integer positions differ there by at least (14·5ⁿ + 6)/4 | That constant tails meet exactly when 4(a − b) + (u − v) = 0; that a shared number needs the carry pattern, and so equal second positions; the scaling and the limit |
| Dust at r = 1/5 | `DustKernel`, `DustLemmas`, `DustTheorem`, `DustMeet`, `DustWidth`, `DustPiece`, `DustPoint` | `checkAll_0`–`checkAll_3`, `chData_eq`, `cover`, `closed`, `img_length`; `pos_even`, `child_link`, `good_tab`, `copy_cover`, `copy_closed`; `inv_all`, `dust`; `w_tsum`, `tail_bound`, `meet_iff_link`; `group_width`; `piece_box`, `piece_compact`, `piece_closed`, `piece_meet`, `group_close`; `bset_cover`, `connected_close`, `connected_point`, `bset_totally_disconnected` | `IsTotallyDisconnected Bset`, `Bset` = all Σ_{j≥0} 5^−(j+1)·t_j over free tails of doubled bend points; no hypothesis. On the way: every linked group has at most 16 pieces at every depth; two different pieces of one depth meet exactly when their positions differ by a link | Only the scaling: `Bset` = (2/5)·K |
| Ring gap | `RingGap` | `ringPair_count`, `others_far`, `ring_gap_lower` | 48 ordered ring pairs; every other pair has squared distance ≥ 4; for ring neighbours, 0 ≤ r ≤ 1/5, every depth: the dot product of their difference with d = P b − P a is at least 2(1 − 5r)/(1 − r) | That no larger bound holds for all depths at once |
| Gap at finite depth | `DepthGap`, `GapDist` | `depth_lower`, `depth_attained`, `depth_nonneg`; `depth_dist` | For a ring pair followed by k more digits, S = r + … + r^k: dot product with d ≥ 2(1 − 4S) for r ≥ 0, and some tails reach it; for 0 ≤ r ≤ 1/5 also 1 − 4S ≥ 0 and squared distance ≥ 2(1 − 4S)² | The closed form of S and the square root |
| Address numbers at a contact: parity, 3-step start, bound 3 + 1/575 | `ClockParity`, `ContactWalk`, `ClockBound` | `colour_flip`, `tails_opposite`, `walk_odd`, `gap_parity`, `contact_gap_parity`; `tails_not_qturn`, `contact_walk_ge_three`; `gap_bound` | Every quarter turn flips the colour; contact tails have opposite colours; a walk between them is odd and has at least 3 steps; if the walk has 23·D + b − a steps, consecutive gaps alternate in parity; if D(0) = 1, D(k+1) = 24·D(k) + l(k) − i(k) with digits 0 to 23, neighbouring gaps have opposite parity and 23 − i(0) + l(0) ≥ 3, then D(N+1) ≥ 3·24^N + 1 + B(N), with B as in the file | That the walk between the tails has 23·D + b − a steps (worlds joined one after the other), so that the hypotheses hold together; the limit 3 + 1/575 and that it is sharp |
| Two bends read as a whole: the finite table | `TwoBendsTable` | `mask_count`, `F4_…` (12), `F5_…` (6) | 225 edge sets; for one light, equal ink and equal degrees force equal edge sets; exactly 64 ordered end shifts, all at opposite corners; for two lights of different classes none are left | That every light angle in a class gives the same table; the steps from the table to whole paths |
| A meeting repeats itself | `MeetTails` | `meet_tails`, `meet_tails_count`, `meet_tails_loop`, `wide_bound_fails`, `meet_colour`, `meet_walk_ge_three` | At a link, a pair of next digits whose remainder is at most 3/2 in every coordinate has u − v = 4 · link; exactly 2 pairs per link; what is left is the same link again | That pieces sharing a limit point must pass the bound used here |
| Counts at r = 1/3 and 1/4 | `CarryCount` | `counts`, `recurrence` (each for both ratios) | The automata give 24, 468, 8,676, 157,932, 2,855,124 at 1/3 and 24, 528, 11,328, 241,728, 5,152,128 at 1/4; v(n+3) = 25·v(n+2) − 126·v(n+1) at 1/3 and 26·v(n+2) − 100·v(n+1) at 1/4, for every n ≥ 0 (so from depth 1 on) | That the automata count exactly the distinct points |
| Covering lemma | `CoverLemma` | `wsum_add_mem`, `attractor_isCompact`, `subset_attractor_of_cover` | In any complete real normed space, with finitely many digits (at least one) and 0 ≤ r < 1: a bounded set lies in the limit set if each of its points lies in a copy of the set shrunk by r^m along an allowed word of some length m ≥ 1 | That a given finite set of cells satisfies the covering condition |

Some comments in the files name facts of the written notes (F3, F4, Theorem 1). The statements in the files stand on their own.
