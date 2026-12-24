# Exhaustive checks

Each script writes its result to `results/`. The files there are the recorded runs. Run from the repository folder,
after `pip install -r requirements.txt`.

| Script | What it checks | Time |
|---|---|---|
| `collisions.py` (with `search.py`, `bound.py`) | smallest ratio with a collision at depths 2 to 6, each with a witness; the 1/5 guarantee in exact fractions | about 1 minute |
| `window.py` | how close neighbouring copies come for ratios just below 1/5, in exact fractions | seconds |
| `digit_system.py` | which copies touch at `r = 1/5`, along what set, and the dimensions | seconds |
| `components.py` | what holds together at `r = 1/5`, by direct count | seconds |
| `dust_certificate.py` | the finite certificate behind the dust proof: 60 shapes, none larger than 16 pieces | seconds |
| `recount/dots_only.c` | the same 8,848,512 from the 24 dots alone, with none of the package's turning formulas (written by GPT as a review check) | 5 seconds |
| `recount.py` | the 8,848,512 rule tours, by a full list and by a second method that never lists a tour | minutes, 1.2 GB of memory |
| `recount.py --quick` | the same totals with one run of the second method | about 1 minute |
| `reverse_read_all.py` | the reader on every rule tour at each of its 24 steps | about 1 minute |
| `reverse_read_all.py --full` | also every tour without the rule, 1,151,330,304 in all | much longer |

`recount.py` and `reverse_read_all.py` compile the C programs in `recount/` and `rr/` with the system compiler.

A new run overwrites the recorded files. The timings change every time, and the short forms (`--quick`, or no `--full`)
record less than the full runs stored here; `git checkout checks/results` brings the recorded files back.

Example: `python checks/scripts/collisions.py`

`cc -O3 checks/recount/dots_only.c -o dots_only && ./dots_only` prints the count.

## What the search can and cannot decide

`search.py` finds candidate ratios with rounded roots. Each hit is then settled exactly: its difference vectors must have a
common polynomial with a root strictly inside the interval. Two ratios closer together than 1e-7, or one that close
to an end of the interval, are not told apart. The proof below does not use the search.

## Why the smallest colliding ratio is what it is

Double all coordinates, so the dots are the signed arrangements of (3, 1, 0). Two different addresses of length `k` share a
point when `d0 + r·d1 + … + r^(k−1)·d(k−1) = 0`, where each `d` is a difference of two dots. Drop equal leading digits, so `d0 ≠ 0`
(this only shortens the sum). Write `S = r + r² + … + r^(k−1)`.

1. If a coordinate of `d0` is 2 or more in size: no difference has a coordinate above 6, so `6S ≥ 2`, and `S ≥ 1/3`.
2. Otherwise every coordinate of `d0` is −1, 0 or 1. The coordinates of a dot have an even sum, so those of `d0` do too, and
   exactly two of them are not zero. Take these two with the signs that make them add to 2. For any dot, two coordinates add to at
   most 4 in size, so for any difference to at most 8. Hence `8S ≥ 2`, and `S ≥ 1/4`.
3. `S = 1/4` is reached: `d0 = (−1, −1, 0)` and every later `d = (4, 4, 0)`.

So the smallest ratio at depth `k` solves `4(r + … + r^(k−1)) = 1`. For endless sums `r/(1−r) = 1/4` gives `r = 1/5`, and the ratios
fall to it: at every `r > 1/5` below 1 the endless sum exceeds 1/4, so from some depth on the smallest colliding ratio lies below `r`. This does
not say that every ratio above 1/5 has a collision. (This is Theorem 1 of the study's exact-results note, 16 December 2026, which is not in this repository.)
