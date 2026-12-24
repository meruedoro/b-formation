# The B formation

Take a **B**: two half bends and one straight line. Turn it around its centre by quarter turns until every
orientation has been used once. There are 24 of them, one for each hour of a day. Then put a smaller, complete
copy at each of the 24 places, and a smaller one inside each of those, and so on inward.

This repository holds the mathematics of that shape: a small Python package, a viewer, a command line, exhaustive
checks, and proofs in Lean.

**Look first: [open the viewer](https://meruedoro.github.io/b-formation/viewer/B_formation_viewer.html).** It runs in your
browser and shows seven scenes. To use it offline, download [`viewer/B_formation_viewer.html`](viewer/B_formation_viewer.html):
it is one file and needs nothing else.

## The model in five lines

- **Position:** the straight line points in one of 6 directions, the bends to one of 4 sides. That gives 24 positions.
- **Dot:** each position marks one point, `1.5 · line + 0.5 · bend`. The 24 dots are the signed arrangements of (3/2, 1/2, 0).
- **Tour:** start at one fixed position (line up, bends to +x). 24 quarter turns about the fixed axes x, y, z visit every
  position once; the 24th turn, the closing turn, comes home. A tour and its reverse count as two.
- **Rule:** no two turns in a row use the same axis. This goes all the way round: turns 23 and 24, and turns 24 and 1, too.
- **Address:** `24.7.15.3` means place 7, then place 15 inside it, then place 3 inside that. Each level is smaller by a ratio `r`.

In numbers: a tour numbers the 24 dots `p0` to `p23`, and the leading 24 only names the whole. The point of `24.7.15.3` is
`p7 + r·p15 + r²·p3`. In the example tour (seed 0) `p7 = (−1/2, 0, 3/2)`, `p15 = (3/2, −1/2, 0)`, `p3 = (0, 3/2, 1/2)`, so at
`r = 0.14` the point is `(−0.29, −0.0406, 1.5098)`. Another tour numbers the dots differently and gives another point.

## What is known

| Result | How it is known |
|---|---|
| For every ratio `0 < r ≤ 1/5`, two different addresses of the same length never share a point, at any depth | Proven in Lean |
| 1/5 cannot be improved: at depth `k` the smallest ratio with a collision solves `4(r + r² + … + r^(k−1)) = 1`. That is 0.25, 0.2071, 0.2013, 0.2003, 0.20005 at depths 2 to 6, falling to 1/5 | Short proof in `checks/README.md`; a computer search to depth 6 agrees |
| At `r = 1/5`, the point of an address of known depth gives its positions back, from remainders mod 5 | Proven in Lean |
| At `r = 1/5` the endless shape is dust: no connected piece is larger than a point. Some endless addresses share a point there | Dust: proven in Lean for a copy of the shape scaled by 2/5, which changes nothing about connectedness |
| In every tour the turns about x, y and z are equal in number mod 3, with or without the rule | Proven in Lean |
| 8,848,512 tours from a fixed start keep the rule | Computed three ways: every tour listed, a count that lists none, and a count from the 24 dots alone |
| **Draw a tour as a long exposure: all dots and trails, no order. With the rule, the picture and its first dot give the order back** | Computed for every such tour, stopped after each of 1 to 24 shots: 212,364,288 cases, 0 misreads |
| Without the rule the same reader fails for most tours: it reads 433,202,864 of all 1,151,330,304 tours (24 shots) correctly | Computed for every tour; about this reader, not every possible one |

`lean/README.md` lists the 93 main Lean theorems and names the steps that are still done by hand. `checks/README.md` says
what each program checks and how long it takes.

## Run it

Needs Python 3.10 or later, and a C compiler for some of the tests.

```
python3 -m venv .venv && . .venv/bin/activate
pip install -r requirements.txt
python -m pytest            # about 3 minutes
```

```
./bf ratio 1/5              # collisions, guarantee and capacity of a size ratio
./bf address 7.15.3         # value and point of an address
./bf tour --seed 1 -o tour.json
./bf rules tour.json        # is the tour valid, does it keep the rule?
./bf picture tour.json --shots 17 -o picture.json
./bf read picture.json      # counts the steps: 17
./bf --help                 # all 14 commands
```

`python viewer/build_viewer.py` rebuilds the viewer from the code. The proofs: see `lean/README.md`.

| Folder | Content |
|---|---|
| `bformation/` | the package: positions, tours, reading, addresses, decoding (standard library only) |
| `bfcli/`, `bf` | the command line |
| `viewer/` | the page, its template and its builder |
| `checks/` | exhaustive checks and their recorded results |
| `lean/` | the proofs |
| `tests/`, `tools/` | tests, and two short scripts that re-check the main facts |

## Limits

- **What the reader knows:** the first dot, the frame, all dots, and the shape of a quarter arc. It tests each possible arc at
  25 points. The closing turn is not in the picture; with it, two ways would lead away from the first dot.
- **What reading shows:** for pictures made by this model, the path comes back. The reader does not check that a picture
  from elsewhere is valid, it says nothing about who made it, and it is not a way to protect data.
- The pictures are ideal: exact arcs, no camera and no noise.
- Proofs marked "by hand" are written arguments that are not in this repository.
- Parts of this rest on well-known mathematics: the rotation group of the cube, digit systems, self-similar sets.
  Limited literature searches did not find this construction, which is not a claim that it was never described.

## Who

The B formation is Meru's idea and image. The mathematics, code and proofs were worked out by Meru with AI assistants
(Claude and GPT). That is why the proofs are checked by Lean and the counts by more than one method where possible: please check,
and open an issue if something is wrong.

## Licence

Apache 2.0, see `LICENSE`. You may use, change and share this work, also commercially. Copies you pass on must keep the
copyright notices and the text of `NOTICE`, and changed files must say that they were changed.
