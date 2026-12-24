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
| `recount.py` | the 8,848,512 rule tours, by a full list and by a second method that never lists a tour | minutes, 1.2 GB of memory |
| `recount.py --quick` | the same totals with one run of the second method | about 1 minute |
| `reverse_read_all.py` | the reader on every rule tour at each of its 24 steps | about 1 minute |
| `reverse_read_all.py --full` | also every tour without the rule, 1,151,330,304 in all | much longer |

`recount.py` and `reverse_read_all.py` compile the C programs in `recount/` and `rr/` with the system compiler.

A new run overwrites the recorded files. The timings change every time, and the short forms (`--quick`, or no `--full`)
record less than the full runs stored here; `git checkout checks/results` brings the recorded files back.

Example: `python checks/scripts/collisions.py`
