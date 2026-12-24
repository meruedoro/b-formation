# The B formation

Take a **B**: two half bends and one straight line. Turn it around its centre by quarter turns until every
orientation has been used once. There are 24 of them, one for each hour of a day. Then put a smaller, complete
copy at each of the 24 places, and a smaller one inside each of those, and so on inward.

This repository holds the mathematics of that shape: a small Python package, a viewer, a command line, exhaustive
checks, and proofs in Lean.

**Look first:** download [`viewer/B_formation_viewer.html`](viewer/B_formation_viewer.html) and open it in any browser.
It is one file, works offline, and shows seven scenes.

## The model in five lines

- **Position:** the straight line points in one of 6 directions, the bends to one of 4 sides. That gives 24 positions.
- **Dot:** each position marks one point, `1.5 · line + 0.5 · bend`. The 24 dots are the signed arrangements of (3/2, 1/2, 0).
- **Tour:** 24 quarter turns that visit every position once and come home.
- **Rule:** no two turns in a row use the same axis, the closing turn included.
- **Address:** `24.7.15.3` means place 7, then place 15 inside it, then place 3 inside that. Each level is smaller by a ratio `r`.

## What is known

| Result | How it is known |
|---|---|
| For every ratio `0 < r ≤ 1/5`, two different addresses of the same length never share a point, at any depth | Proven in Lean |
| 1/5 cannot be improved: the smallest ratios with a collision fall towards it (0.25, 0.2071, 0.2013, 0.2003, 0.20005 at depths 2 to 6) | Computer search to depth 6 (floating-point, each ratio with a witness and its exact equation); the limit by hand |
| At `r = 1/5`, a point of known depth gives its address back, from remainders mod 5 | Proven in Lean |
| At `r = 1/5` the endless shape is dust: no connected piece is larger than a point | Proven in Lean |
| In every tour the turns about x, y and z are equal in number mod 3, with or without the rule | Proven in Lean |
| 8,848,512 tours from a fixed start keep the rule | Computed: every tour listed, and a second method |
| **Draw a tour as a long exposure, all trails and no order. With the rule, the picture alone gives the order back** | Computed for every such tour at each of its 24 steps: 212,364,288 pictures, 0 misreads |
| Without the rule that fails for most tours: 433,202,864 of 1,151,330,304 full pictures read correctly | Computed for every tour |

`lean/README.md` lists every Lean theorem and names the steps that are still done by hand. `checks/README.md` says
what each program checks and how long it takes.

## Run it

Needs Python 3.10 or later, and a C compiler for three of the tests.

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
./bf read picture.json      # 17, from the picture alone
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

- **Reading a picture back** shows that a trail is well formed. It says nothing about who made it, and it is not a way
  to protect data.
- The pictures are ideal: exact arcs, no camera and no noise.
- Proofs marked "by hand" are written arguments that are not in this repository.
- Parts of this rest on well-known mathematics: the rotation group of the cube, digit systems, self-similar sets.
  Limited literature searches did not find this construction, which is not a claim that it was never described.

## Who

The B formation is Meru's idea and image. The mathematics, code and proofs were worked out by Meru with AI assistants
(Claude and GPT). That is why the proofs are checked by Lean and the counts by two methods where possible: please check,
and open an issue if something is wrong.

## Licence

Apache 2.0, see `LICENSE`. You may use, change and share this work, also commercially. Copies you pass on must keep the
copyright notices and the text of `NOTICE`, and changed files must say that they were changed.
