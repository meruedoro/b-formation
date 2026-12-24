/-!
# Dust at r = 1/5, stage B1′: the finite certificate, checked by the kernel only

Every check runs in the kernel; nothing is handed to compiled code; no Mathlib needed. Pieces of depth k have integer positions; a piece's children are 5m + q with q
one of the 24 `digits`; two pieces are linked when their positions differ by one of the 12 `links`.
For each of the four parents (the root and the shapes with 4, 8 and 16 pieces) the children split into groups,
each a turned and shifted copy of a shape. Instead of searching lists, each child gets a whole-number `key`
and its group is looked up in a decision tree `grp p`. The kernel evaluates six yes/no checks per parent;
the lemmas below turn "yes" into the statements stage B3 needs:
- `chData_eq`: the listed children are exactly `children (reps p)`;
- `img_sub`: every group lies among the children;
- `cover`: every child lies in a group;
- `closed`: a link from a point of a group to another child stays inside that group;
- `img_length`: every group has at most 16 pieces.
-/

namespace BFormation.DustK

abbrev V := Int × Int × Int

/-- Componentwise sum. -/
def add (a b : V) : V := (a.1 + b.1, a.2.1 + b.2.1, a.2.2 + b.2.2)

/-- Five times a position. -/
def five (m : V) : V := (5 * m.1, 5 * m.2.1, 5 * m.2.2)

/-- The 24 doubled bend points. -/
def digits : List V :=
  [(-3, -1, 0), (-3, 0, -1), (-3, 0, 1), (-3, 1, 0), (-1, -3, 0), (-1, 0, -3), (-1, 0, 3), (-1, 3, 0),
    (0, -3, -1), (0, -3, 1), (0, -1, -3), (0, -1, 3), (0, 1, -3), (0, 1, 3), (0, 3, -1), (0, 3, 1),
    (1, -3, 0), (1, 0, -3), (1, 0, 3), (1, 3, 0), (3, -1, 0), (3, 0, -1), (3, 0, 1), (3, 1, 0)]

/-- The 12 links: signed permutations of (1, 1, 0). -/
def links : List V :=
  [(-1, -1, 0), (-1, 0, -1), (-1, 0, 1), (-1, 1, 0), (0, -1, -1), (0, -1, 1), (0, 1, -1), (0, 1, 1),
    (1, -1, 0), (1, 0, -1), (1, 0, 1), (1, 1, 0)]

/-- The 48 signed permutations as data: which input coordinate goes where, and with which sign. -/
def symTab : List ((Nat × Nat × Nat) × (Int × Int × Int)) :=
  [((0, 1, 2), (1, 1, 1)), ((0, 1, 2), (1, 1, -1)), ((0, 1, 2), (1, -1, 1)), ((0, 1, 2), (1, -1, -1)),
   ((0, 1, 2), (-1, 1, 1)), ((0, 1, 2), (-1, 1, -1)), ((0, 1, 2), (-1, -1, 1)), ((0, 1, 2), (-1, -1, -1)),
   ((0, 2, 1), (1, 1, 1)), ((0, 2, 1), (1, 1, -1)), ((0, 2, 1), (1, -1, 1)), ((0, 2, 1), (1, -1, -1)),
   ((0, 2, 1), (-1, 1, 1)), ((0, 2, 1), (-1, 1, -1)), ((0, 2, 1), (-1, -1, 1)), ((0, 2, 1), (-1, -1, -1)),
   ((1, 0, 2), (1, 1, 1)), ((1, 0, 2), (1, 1, -1)), ((1, 0, 2), (1, -1, 1)), ((1, 0, 2), (1, -1, -1)),
   ((1, 0, 2), (-1, 1, 1)), ((1, 0, 2), (-1, 1, -1)), ((1, 0, 2), (-1, -1, 1)), ((1, 0, 2), (-1, -1, -1)),
   ((1, 2, 0), (1, 1, 1)), ((1, 2, 0), (1, 1, -1)), ((1, 2, 0), (1, -1, 1)), ((1, 2, 0), (1, -1, -1)),
   ((1, 2, 0), (-1, 1, 1)), ((1, 2, 0), (-1, 1, -1)), ((1, 2, 0), (-1, -1, 1)), ((1, 2, 0), (-1, -1, -1)),
   ((2, 0, 1), (1, 1, 1)), ((2, 0, 1), (1, 1, -1)), ((2, 0, 1), (1, -1, 1)), ((2, 0, 1), (1, -1, -1)),
   ((2, 0, 1), (-1, 1, 1)), ((2, 0, 1), (-1, 1, -1)), ((2, 0, 1), (-1, -1, 1)), ((2, 0, 1), (-1, -1, -1)),
   ((2, 1, 0), (1, 1, 1)), ((2, 1, 0), (1, 1, -1)), ((2, 1, 0), (1, -1, 1)), ((2, 1, 0), (1, -1, -1)),
   ((2, 1, 0), (-1, 1, 1)), ((2, 1, 0), (-1, 1, -1)), ((2, 1, 0), (-1, -1, 1)), ((2, 1, 0), (-1, -1, -1))]

/-- Coordinate `i` of a position (0, 1, else 2). -/
def coord (v : V) : Nat → Int
  | 0 => v.1
  | 1 => v.2.1
  | _ => v.2.2

/-- Apply a signed permutation given as data. -/
def symE (e : (Nat × Nat × Nat) × (Int × Int × Int)) (v : V) : V :=
  (e.2.1 * coord v e.1.1, e.2.2.1 * coord v e.1.2.1, e.2.2.2 * coord v e.1.2.2)

/-- Children of a list of pieces: 5m + q. -/
def children (R : List V) : List V := R.flatMap (fun m => digits.map (fun q => add (five m) q))

/-- The root (0) and the shapes with 4, 8 and 16 pieces (1, 2, 3). -/
def reps : List (List V) :=
  [[(0, 0, 0)],
   [(0, 0, 0), (0, 1, -1), (0, 1, 1), (0, 2, 0)],
   [(0, 0, 0), (0, 1, -1), (0, 1, 1), (0, 2, 0), (1, -1, 0), (2, -1, -1), (2, -1, 1), (3, -1, 0)],
   [(0, 0, 0), (0, 1, -1), (0, 1, 1), (0, 2, 0), (1, -1, 0), (1, 3, 0), (2, -1, -1), (2, -1, 1),
    (2, 3, -1), (2, 3, 1), (3, -1, 0), (3, 3, 0), (4, 0, 0), (4, 1, -1), (4, 1, 1), (4, 2, 0)]]

/-- For each of the four, the groups of its children: (shape index, symmetry index, shift). -/
def cert : List (List (Nat × Nat × V)) :=
  [[(1, 16, (-1, -3, 0)), (1, 24, (-1, 0, -3)), (1, 0, (-3, -1, 0)), (1, 24, (-1, 0, 3)), (1, 16, (-1, 3, 0)), (1, 0, (3, -1, 0))],
   [(1, 0, (-3, 4, -5)), (3, 32, (0, 3, -1)), (2, 35, (0, 2, -4)), (1, 0, (-3, -1, 0)), (1, 0, (-3, 9, 0)), (2, 33, (0, 8, -4)), (1, 24, (-1, 5, -8)), (1, 16, (-1, 13, 0)), (2, 34, (0, 2, 4)), (2, 32, (0, 8, 4)), (1, 16, (-1, -3, 0)), (1, 0, (3, 4, 5)), (1, 0, (3, -1, 0)), (1, 24, (-1, 5, 8)), (1, 0, (3, 9, 0)), (1, 0, (-3, 4, 5)), (1, 0, (3, 4, -5))],
   [(1, 0, (-3, 4, -5)), (1, 24, (9, -5, 8)), (3, 32, (0, 3, -1)), (2, 35, (0, 2, -4)), (1, 0, (-3, -1, 0)), (1, 0, (-3, 9, 0)), (1, 16, (9, -2, 5)), (2, 33, (0, 8, -4)), (1, 24, (-1, 5, -8)), (1, 16, (-1, 13, 0)), (1, 0, (18, -6, 0)), (1, 24, (9, -5, -8)), (2, 34, (0, 2, 4)), (2, 13, (7, -5, -4)), (1, 16, (9, -2, -5)), (3, 8, (8, -5, -1)), (1, 16, (9, -8, -5)), (2, 32, (0, 8, 4)), (2, 8, (13, -5, 4)), (2, 6, (2, -4, 0)), (1, 0, (3, 4, 5)), (1, 16, (4, -8, 0)), (2, 0, (3, -1, 0)), (1, 24, (-1, 5, 8)), (2, 9, (13, -5, -4)), (2, 12, (7, -5, 4)), (1, 0, (3, 9, 0)), (1, 0, (-3, 4, 5)), (1, 16, (14, -8, 0)), (1, 16, (9, -8, 5)), (1, 16, (14, -2, 0)), (1, 0, (3, 4, -5))],
   [(1, 0, (23, 9, 0)), (2, 6, (17, 11, 0)), (1, 16, (9, -2, 5)), (2, 12, (7, 15, 4)), (1, 0, (-3, 9, 0)), (3, 32, (20, 3, -1)), (2, 13, (7, -5, -4)), (1, 0, (23, 4, 5)), (1, 24, (9, -5, -8)), (1, 16, (9, -2, -5)), (2, 4, (2, 14, 0)), (3, 8, (8, -5, -1)), (1, 24, (9, -5, 8)), (2, 35, (0, 2, -4)), (2, 34, (0, 2, 4)), (2, 2, (3, 11, 0)), (2, 9, (13, 15, -4)), (1, 16, (9, 12, 5)), (1, 16, (4, -8, 0)), (3, 32, (0, 3, -1)), (2, 33, (20, 8, -4)), (1, 24, (-1, 5, 8)), (2, 35, (20, 2, -4)), (1, 16, (14, 18, 0)), (2, 32, (0, 8, 4)), (2, 0, (18, 14, 0)), (1, 24, (9, 15, -8)), (2, 33, (0, 8, -4)), (2, 13, (7, 15, -4)), (1, 24, (19, 5, 8)), (2, 9, (13, -5, -4)), (1, 0, (23, 4, -5)), (1, 0, (17, 4, 5)), (2, 4, (17, -1, 0)), (2, 34, (20, 2, 4)), (1, 0, (3, 4, 5)), (1, 16, (9, 12, -5)), (2, 8, (13, -5, 4)), (2, 32, (20, 8, 4)), (2, 6, (2, -4, 0)), (1, 0, (-3, 4, 5)), (1, 0, (17, 4, -5)), (1, 0, (3, 4, -5)), (2, 8, (13, 15, 4)), (2, 0, (3, -1, 0)), (2, 12, (7, -5, 4)), (1, 16, (9, -8, 5)), (1, 0, (-3, 4, -5)), (2, 2, (18, -4, 0)), (1, 16, (4, 18, 0)), (1, 0, (-3, -1, 0)), (3, 8, (8, 15, -1)), (1, 16, (9, 18, 5)), (1, 0, (23, -1, 0)), (1, 16, (9, -8, -5)), (1, 16, (9, 18, -5)), (1, 24, (9, 15, 8)), (1, 16, (14, -8, 0)), (1, 24, (19, 5, -8)), (1, 24, (-1, 5, -8))]]

/-- Placeholder for out-of-range lookups. -/
def dflt : Nat × Nat × V := (0, 0, (0, 0, 0))

/-- The points of one group: shape `c.1`, turned by symmetry `c.2.1`, shifted by `c.2.2`. -/
def img (c : Nat × Nat × V) : List V :=
  (reps.getD c.1 []).map (fun x => add (symE (symTab.getD c.2.1 ((0, 1, 2), (1, 1, 1))) x) c.2.2)

/-- Group `i` of parent `p`. -/
def grpOf (p i : Nat) : List V := img ((cert.getD p []).getD i dflt)

/-- Number of groups of parent `p`. -/
def ngrp (p : Nat) : Nat := (cert.getD p []).length

/-- A whole-number key for a position (coordinates stay well inside ±64). -/
def key (v : V) : Nat := (((v.1 + 64) * 128 + (v.2.1 + 64)) * 128 + (v.2.2 + 64)).toNat

/-- The children of parent 0, listed. -/
def chData0 : List V :=
  [(-3, -1, 0), (-3, 0, -1), (-3, 0, 1), (-3, 1, 0), (-1, -3, 0), (-1, 0, -3), (-1, 0, 3), (-1, 3, 0),
    (0, -3, -1), (0, -3, 1), (0, -1, -3), (0, -1, 3), (0, 1, -3), (0, 1, 3), (0, 3, -1), (0, 3, 1),
    (1, -3, 0), (1, 0, -3), (1, 0, 3), (1, 3, 0), (3, -1, 0), (3, 0, -1), (3, 0, 1), (3, 1, 0)]

/-- Group number of a child of parent 0, by its key (decision tree). -/
def grp0 (k : Nat) : Option Nat :=
  if k < 1056957 then
    if k < 1040451 then
      if k < 1007808 then
        if k < 1007679 then
          if k == 1007552 then some 2 else none
        else
          if k == 1007679 then some 2 else if k == 1007681 then some 2 else none
      else
        if k < 1040064 then
          if k == 1007808 then some 2 else none
        else
          if k == 1040064 then some 0 else if k == 1040445 then some 1 else none
    else
      if k < 1056449 then
        if k < 1040832 then
          if k == 1040451 then some 3 else none
        else
          if k == 1040832 then some 4 else if k == 1056447 then some 0 else none
      else
        if k < 1056701 then
          if k == 1056449 then some 0 else none
        else
          if k == 1056701 then some 1 else if k == 1056707 then some 3 else none
  else
    if k < 1073219 then
      if k < 1057217 then
        if k < 1056963 then
          if k == 1056957 then some 1 else none
        else
          if k == 1056963 then some 3 else if k == 1057215 then some 4 else none
      else
        if k < 1072832 then
          if k == 1057217 then some 4 else none
        else
          if k == 1072832 then some 0 else if k == 1073213 then some 1 else none
    else
      if k < 1105983 then
        if k < 1073600 then
          if k == 1073219 then some 3 else none
        else
          if k == 1073600 then some 4 else if k == 1105856 then some 5 else none
      else
        if k < 1105985 then
          if k == 1105983 then some 5 else none
        else
          if k == 1105985 then some 5 else if k == 1106112 then some 5 else none

/-- The children of parent 1, listed. -/
def chData1 : List V :=
  [(-3, -1, 0), (-3, 0, -1), (-3, 0, 1), (-3, 1, 0), (-1, -3, 0), (-1, 0, -3), (-1, 0, 3), (-1, 3, 0),
    (0, -3, -1), (0, -3, 1), (0, -1, -3), (0, -1, 3), (0, 1, -3), (0, 1, 3), (0, 3, -1), (0, 3, 1),
    (1, -3, 0), (1, 0, -3), (1, 0, 3), (1, 3, 0), (3, -1, 0), (3, 0, -1), (3, 0, 1), (3, 1, 0),
    (-3, 4, -5), (-3, 5, -6), (-3, 5, -4), (-3, 6, -5), (-1, 2, -5), (-1, 5, -8), (-1, 5, -2), (-1, 8, -5),
    (0, 2, -6), (0, 2, -4), (0, 4, -8), (0, 4, -2), (0, 6, -8), (0, 6, -2), (0, 8, -6), (0, 8, -4),
    (1, 2, -5), (1, 5, -8), (1, 5, -2), (1, 8, -5), (3, 4, -5), (3, 5, -6), (3, 5, -4), (3, 6, -5),
    (-3, 4, 5), (-3, 5, 4), (-3, 5, 6), (-3, 6, 5), (-1, 2, 5), (-1, 5, 2), (-1, 5, 8), (-1, 8, 5),
    (0, 2, 4), (0, 2, 6), (0, 4, 2), (0, 4, 8), (0, 6, 2), (0, 6, 8), (0, 8, 4), (0, 8, 6),
    (1, 2, 5), (1, 5, 2), (1, 5, 8), (1, 8, 5), (3, 4, 5), (3, 5, 4), (3, 5, 6), (3, 6, 5),
    (-3, 9, 0), (-3, 10, -1), (-3, 10, 1), (-3, 11, 0), (-1, 7, 0), (-1, 10, -3), (-1, 10, 3), (-1, 13, 0),
    (0, 7, -1), (0, 7, 1), (0, 9, -3), (0, 9, 3), (0, 11, -3), (0, 11, 3), (0, 13, -1), (0, 13, 1),
    (1, 7, 0), (1, 10, -3), (1, 10, 3), (1, 13, 0), (3, 9, 0), (3, 10, -1), (3, 10, 1), (3, 11, 0)]

/-- Group number of a child of parent 1, by its key (decision tree). -/
def grp1 (k : Nat) : Option Nat :=
  if k < 1057592 then
    if k < 1041090 then
      if k < 1008832 then
        if k < 1008314 then
          if k < 1007808 then
            if k < 1007679 then
              if k == 1007552 then some 3 else none
            else
              if k == 1007679 then some 3 else if k == 1007681 then some 3 else none
          else
            if k < 1008187 then
              if k == 1007808 then some 3 else none
            else
              if k == 1008187 then some 0 else if k == 1008197 then some 15 else none
        else
          if k < 1008326 then
            if k < 1008316 then
              if k == 1008314 then some 0 else none
            else
              if k == 1008316 then some 0 else if k == 1008324 then some 15 else none
          else
            if k < 1008443 then
              if k == 1008326 then some 15 else none
            else
              if k == 1008443 then some 0 else if k == 1008453 then some 15 else none
      else
        if k < 1040451 then
          if k < 1009088 then
            if k < 1008959 then
              if k == 1008832 then some 4 else none
            else
              if k == 1008959 then some 4 else if k == 1008961 then some 4 else none
          else
            if k < 1040064 then
              if k == 1009088 then some 4 else none
            else
              if k == 1040064 then some 10 else if k == 1040445 then some 2 else none
        else
          if k < 1040832 then
            if k < 1040699 then
              if k == 1040451 then some 8 else none
            else
              if k == 1040699 then some 2 else if k == 1040709 then some 8 else none
          else
            if k < 1041080 then
              if k == 1040832 then some 1 else none
            else
              if k == 1041080 then some 6 else if k == 1041086 then some 1 else none
    else
      if k < 1056957 then
        if k < 1041731 then
          if k < 1041467 then
            if k < 1041096 then
              if k == 1041090 then some 1 else none
            else
              if k == 1041096 then some 13 else if k == 1041344 then some 1 else none
          else
            if k < 1041477 then
              if k == 1041467 then some 5 else none
            else
              if k == 1041477 then some 9 else if k == 1041725 then some 5 else none
        else
          if k < 1056449 then
            if k < 1042112 then
              if k == 1041731 then some 9 else none
            else
              if k == 1042112 then some 7 else if k == 1056447 then some 10 else none
          else
            if k < 1056701 then
              if k == 1056449 then some 10 else none
            else
              if k == 1056701 then some 2 else if k == 1056707 then some 8 else none
      else
        if k < 1057215 then
          if k < 1057084 then
            if k < 1056963 then
              if k == 1056957 then some 2 else none
            else
              if k == 1056963 then some 8 else if k == 1057082 then some 2 else none
          else
            if k < 1057092 then
              if k == 1057084 then some 2 else none
            else
              if k == 1057092 then some 8 else if k == 1057094 then some 8 else none
        else
          if k < 1057342 then
            if k < 1057217 then
              if k == 1057215 then some 1 else none
            else
              if k == 1057217 then some 1 else if k == 1057336 then some 6 else none
          else
            if k < 1057346 then
              if k == 1057342 then some 1 else none
            else
              if k == 1057346 then some 1 else if k == 1057352 then some 13 else none
  else
    if k < 1073858 then
      if k < 1058237 then
        if k < 1057850 then
          if k < 1057608 then
            if k < 1057598 then
              if k == 1057592 then some 6 else none
            else
              if k == 1057598 then some 1 else if k == 1057602 then some 1 else none
          else
            if k < 1057727 then
              if k == 1057608 then some 13 else none
            else
              if k == 1057727 then some 1 else if k == 1057729 then some 1 else none
        else
          if k < 1057862 then
            if k < 1057852 then
              if k == 1057850 then some 5 else none
            else
              if k == 1057852 then some 5 else if k == 1057860 then some 9 else none
          else
            if k < 1057981 then
              if k == 1057862 then some 9 else none
            else
              if k == 1057981 then some 5 else if k == 1057987 then some 9 else none
      else
        if k < 1073219 then
          if k < 1058497 then
            if k < 1058243 then
              if k == 1058237 then some 5 else none
            else
              if k == 1058243 then some 9 else if k == 1058495 then some 7 else none
          else
            if k < 1072832 then
              if k == 1058497 then some 7 else none
            else
              if k == 1072832 then some 10 else if k == 1073213 then some 2 else none
        else
          if k < 1073600 then
            if k < 1073467 then
              if k == 1073219 then some 8 else none
            else
              if k == 1073467 then some 2 else if k == 1073477 then some 8 else none
          else
            if k < 1073848 then
              if k == 1073600 then some 1 else none
            else
              if k == 1073848 then some 6 else if k == 1073854 then some 1 else none
    else
      if k < 1106491 then
        if k < 1074499 then
          if k < 1074235 then
            if k < 1073864 then
              if k == 1073858 then some 1 else none
            else
              if k == 1073864 then some 13 else if k == 1074112 then some 1 else none
          else
            if k < 1074245 then
              if k == 1074235 then some 5 else none
            else
              if k == 1074245 then some 9 else if k == 1074493 then some 5 else none
        else
          if k < 1105983 then
            if k < 1074880 then
              if k == 1074499 then some 9 else none
            else
              if k == 1074880 then some 7 else if k == 1105856 then some 12 else none
          else
            if k < 1105985 then
              if k == 1105983 then some 12 else none
            else
              if k == 1105985 then some 12 else if k == 1106112 then some 12 else none
      else
        if k < 1106747 then
          if k < 1106620 then
            if k < 1106501 then
              if k == 1106491 then some 16 else none
            else
              if k == 1106501 then some 11 else if k == 1106618 then some 16 else none
          else
            if k < 1106628 then
              if k == 1106620 then some 16 else none
            else
              if k == 1106628 then some 11 else if k == 1106630 then some 11 else none
        else
          if k < 1107263 then
            if k < 1106757 then
              if k == 1106747 then some 16 else none
            else
              if k == 1106757 then some 11 else if k == 1107136 then some 14 else none
          else
            if k < 1107265 then
              if k == 1107263 then some 14 else none
            else
              if k == 1107265 then some 14 else if k == 1107392 then some 14 else none

/-- The children of parent 2, listed. -/
def chData2 : List V :=
  [(-3, -1, 0), (-3, 0, -1), (-3, 0, 1), (-3, 1, 0), (-1, -3, 0), (-1, 0, -3), (-1, 0, 3), (-1, 3, 0),
    (0, -3, -1), (0, -3, 1), (0, -1, -3), (0, -1, 3), (0, 1, -3), (0, 1, 3), (0, 3, -1), (0, 3, 1),
    (1, -3, 0), (1, 0, -3), (1, 0, 3), (1, 3, 0), (3, -1, 0), (3, 0, -1), (3, 0, 1), (3, 1, 0),
    (-3, 4, -5), (-3, 5, -6), (-3, 5, -4), (-3, 6, -5), (-1, 2, -5), (-1, 5, -8), (-1, 5, -2), (-1, 8, -5),
    (0, 2, -6), (0, 2, -4), (0, 4, -8), (0, 4, -2), (0, 6, -8), (0, 6, -2), (0, 8, -6), (0, 8, -4),
    (1, 2, -5), (1, 5, -8), (1, 5, -2), (1, 8, -5), (3, 4, -5), (3, 5, -6), (3, 5, -4), (3, 6, -5),
    (-3, 4, 5), (-3, 5, 4), (-3, 5, 6), (-3, 6, 5), (-1, 2, 5), (-1, 5, 2), (-1, 5, 8), (-1, 8, 5),
    (0, 2, 4), (0, 2, 6), (0, 4, 2), (0, 4, 8), (0, 6, 2), (0, 6, 8), (0, 8, 4), (0, 8, 6),
    (1, 2, 5), (1, 5, 2), (1, 5, 8), (1, 8, 5), (3, 4, 5), (3, 5, 4), (3, 5, 6), (3, 6, 5),
    (-3, 9, 0), (-3, 10, -1), (-3, 10, 1), (-3, 11, 0), (-1, 7, 0), (-1, 10, -3), (-1, 10, 3), (-1, 13, 0),
    (0, 7, -1), (0, 7, 1), (0, 9, -3), (0, 9, 3), (0, 11, -3), (0, 11, 3), (0, 13, -1), (0, 13, 1),
    (1, 7, 0), (1, 10, -3), (1, 10, 3), (1, 13, 0), (3, 9, 0), (3, 10, -1), (3, 10, 1), (3, 11, 0),
    (2, -6, 0), (2, -5, -1), (2, -5, 1), (2, -4, 0), (4, -8, 0), (4, -5, -3), (4, -5, 3), (4, -2, 0),
    (5, -8, -1), (5, -8, 1), (5, -6, -3), (5, -6, 3), (5, -4, -3), (5, -4, 3), (5, -2, -1), (5, -2, 1),
    (6, -8, 0), (6, -5, -3), (6, -5, 3), (6, -2, 0), (8, -6, 0), (8, -5, -1), (8, -5, 1), (8, -4, 0),
    (7, -6, -5), (7, -5, -6), (7, -5, -4), (7, -4, -5), (9, -8, -5), (9, -5, -8), (9, -5, -2), (9, -2, -5),
    (10, -8, -6), (10, -8, -4), (10, -6, -8), (10, -6, -2), (10, -4, -8), (10, -4, -2), (10, -2, -6), (10, -2, -4),
    (11, -8, -5), (11, -5, -8), (11, -5, -2), (11, -2, -5), (13, -6, -5), (13, -5, -6), (13, -5, -4), (13, -4, -5),
    (7, -6, 5), (7, -5, 4), (7, -5, 6), (7, -4, 5), (9, -8, 5), (9, -5, 2), (9, -5, 8), (9, -2, 5),
    (10, -8, 4), (10, -8, 6), (10, -6, 2), (10, -6, 8), (10, -4, 2), (10, -4, 8), (10, -2, 4), (10, -2, 6),
    (11, -8, 5), (11, -5, 2), (11, -5, 8), (11, -2, 5), (13, -6, 5), (13, -5, 4), (13, -5, 6), (13, -4, 5),
    (12, -6, 0), (12, -5, -1), (12, -5, 1), (12, -4, 0), (14, -8, 0), (14, -5, -3), (14, -5, 3), (14, -2, 0),
    (15, -8, -1), (15, -8, 1), (15, -6, -3), (15, -6, 3), (15, -4, -3), (15, -4, 3), (15, -2, -1), (15, -2, 1),
    (16, -8, 0), (16, -5, -3), (16, -5, 3), (16, -2, 0), (18, -6, 0), (18, -5, -1), (18, -5, 1), (18, -4, 0)]

/-- Group number of a child of parent 2, by its key (decision tree). -/
def grp2 (k : Nat) : Option Nat :=
  if k < 1107136 then
    if k < 1057592 then
      if k < 1041090 then
        if k < 1008832 then
          if k < 1008314 then
            if k < 1007808 then
              if k < 1007679 then
                if k == 1007552 then some 4 else none
              else
                if k == 1007679 then some 4 else if k == 1007681 then some 4 else none
            else
              if k < 1008187 then
                if k == 1007808 then some 4 else none
              else
                if k == 1008187 then some 0 else if k == 1008197 then some 27 else none
          else
            if k < 1008326 then
              if k < 1008316 then
                if k == 1008314 then some 0 else none
              else
                if k == 1008316 then some 0 else if k == 1008324 then some 27 else none
            else
              if k < 1008443 then
                if k == 1008326 then some 27 else none
              else
                if k == 1008443 then some 0 else if k == 1008453 then some 27 else none
        else
          if k < 1040451 then
            if k < 1009088 then
              if k < 1008959 then
                if k == 1008832 then some 5 else none
              else
                if k == 1008959 then some 5 else if k == 1008961 then some 5 else none
            else
              if k < 1040064 then
                if k == 1009088 then some 5 else none
              else
                if k == 1040064 then some 19 else if k == 1040445 then some 3 else none
          else
            if k < 1040832 then
              if k < 1040699 then
                if k == 1040451 then some 12 else none
              else
                if k == 1040699 then some 3 else if k == 1040709 then some 12 else none
            else
              if k < 1041080 then
                if k == 1040832 then some 2 else none
              else
                if k == 1041080 then some 8 else if k == 1041086 then some 2 else none
      else
        if k < 1056957 then
          if k < 1041731 then
            if k < 1041467 then
              if k < 1041096 then
                if k == 1041090 then some 2 else none
              else
                if k == 1041096 then some 23 else if k == 1041344 then some 2 else none
            else
              if k < 1041477 then
                if k == 1041467 then some 7 else none
              else
                if k == 1041477 then some 17 else if k == 1041725 then some 7 else none
          else
            if k < 1056449 then
              if k < 1042112 then
                if k == 1041731 then some 17 else none
              else
                if k == 1042112 then some 9 else if k == 1056447 then some 19 else none
            else
              if k < 1056701 then
                if k == 1056449 then some 19 else none
              else
                if k == 1056701 then some 3 else if k == 1056707 then some 12 else none
        else
          if k < 1057215 then
            if k < 1057084 then
              if k < 1056963 then
                if k == 1056957 then some 3 else none
              else
                if k == 1056963 then some 12 else if k == 1057082 then some 3 else none
            else
              if k < 1057092 then
                if k == 1057084 then some 3 else none
              else
                if k == 1057092 then some 12 else if k == 1057094 then some 12 else none
          else
            if k < 1057342 then
              if k < 1057217 then
                if k == 1057215 then some 2 else none
              else
                if k == 1057217 then some 2 else if k == 1057336 then some 8 else none
            else
              if k < 1057346 then
                if k == 1057342 then some 2 else none
              else
                if k == 1057346 then some 2 else if k == 1057352 then some 23 else none
    else
      if k < 1073858 then
        if k < 1058237 then
          if k < 1057850 then
            if k < 1057608 then
              if k < 1057598 then
                if k == 1057592 then some 8 else none
              else
                if k == 1057598 then some 2 else if k == 1057602 then some 2 else none
            else
              if k < 1057727 then
                if k == 1057608 then some 23 else none
              else
                if k == 1057727 then some 2 else if k == 1057729 then some 2 else none
          else
            if k < 1057862 then
              if k < 1057852 then
                if k == 1057850 then some 7 else none
              else
                if k == 1057852 then some 7 else if k == 1057860 then some 17 else none
            else
              if k < 1057981 then
                if k == 1057862 then some 17 else none
              else
                if k == 1057981 then some 7 else if k == 1057987 then some 17 else none
        else
          if k < 1073219 then
            if k < 1058497 then
              if k < 1058243 then
                if k == 1058237 then some 7 else none
              else
                if k == 1058243 then some 17 else if k == 1058495 then some 9 else none
            else
              if k < 1072832 then
                if k == 1058497 then some 9 else none
              else
                if k == 1072832 then some 19 else if k == 1073213 then some 3 else none
          else
            if k < 1073600 then
              if k < 1073467 then
                if k == 1073219 then some 12 else none
              else
                if k == 1073467 then some 3 else if k == 1073477 then some 12 else none
            else
              if k < 1073848 then
                if k == 1073600 then some 2 else none
              else
                if k == 1073848 then some 8 else if k == 1073854 then some 2 else none
      else
        if k < 1105856 then
          if k < 1074499 then
            if k < 1074235 then
              if k < 1073864 then
                if k == 1073858 then some 2 else none
              else
                if k == 1073864 then some 23 else if k == 1074112 then some 2 else none
            else
              if k < 1074245 then
                if k == 1074235 then some 7 else none
              else
                if k == 1074245 then some 17 else if k == 1074493 then some 7 else none
          else
            if k < 1088959 then
              if k < 1074880 then
                if k == 1074499 then some 17 else none
              else
                if k == 1074880 then some 9 else if k == 1088832 then some 19 else none
            else
              if k < 1088961 then
                if k == 1088959 then some 19 else none
              else
                if k == 1088961 then some 19 else if k == 1089088 then some 19 else none
        else
          if k < 1106618 then
            if k < 1106112 then
              if k < 1105983 then
                if k == 1105856 then some 22 else none
              else
                if k == 1105983 then some 22 else if k == 1105985 then some 22 else none
            else
              if k < 1106491 then
                if k == 1106112 then some 22 else none
              else
                if k == 1106491 then some 31 else if k == 1106501 then some 20 else none
          else
            if k < 1106630 then
              if k < 1106620 then
                if k == 1106618 then some 31 else none
              else
                if k == 1106620 then some 31 else if k == 1106628 then some 20 else none
            else
              if k < 1106747 then
                if k == 1106630 then some 20 else none
              else
                if k == 1106747 then some 31 else if k == 1106757 then some 20 else none
  else
    if k < 1220152 then
      if k < 1170884 then
        if k < 1138237 then
          if k < 1121731 then
            if k < 1107392 then
              if k < 1107263 then
                if k == 1107136 then some 26 else none
              else
                if k == 1107263 then some 26 else if k == 1107265 then some 26 else none
            else
              if k < 1121344 then
                if k == 1107392 then some 26 else none
              else
                if k == 1121344 then some 21 else if k == 1121725 then some 13 else none
          else
            if k < 1137729 then
              if k < 1122112 then
                if k == 1121731 then some 25 else none
              else
                if k == 1122112 then some 22 else if k == 1137727 then some 21 else none
            else
              if k < 1137981 then
                if k == 1137729 then some 21 else none
              else
                if k == 1137981 then some 13 else if k == 1137987 then some 25 else none
        else
          if k < 1154499 then
            if k < 1138497 then
              if k < 1138243 then
                if k == 1138237 then some 13 else none
              else
                if k == 1138243 then some 25 else if k == 1138495 then some 22 else none
            else
              if k < 1154112 then
                if k == 1138497 then some 22 else none
              else
                if k == 1154112 then some 21 else if k == 1154493 then some 13 else none
          else
            if k < 1170757 then
              if k < 1154880 then
                if k == 1154499 then some 25 else none
              else
                if k == 1154880 then some 22 else if k == 1170747 then some 13 else none
            else
              if k < 1170874 then
                if k == 1170757 then some 25 else none
              else
                if k == 1170874 then some 13 else if k == 1170876 then some 13 else none
      else
        if k < 1203650 then
          if k < 1187265 then
            if k < 1171013 then
              if k < 1170886 then
                if k == 1170884 then some 25 else none
              else
                if k == 1170886 then some 25 else if k == 1171003 then some 13 else none
            else
              if k < 1187136 then
                if k == 1171013 then some 25 else none
              else
                if k == 1187136 then some 15 else if k == 1187263 then some 15 else none
          else
            if k < 1203269 then
              if k < 1187392 then
                if k == 1187265 then some 15 else none
              else
                if k == 1187392 then some 15 else if k == 1203259 then some 16 else none
            else
              if k < 1203640 then
                if k == 1203269 then some 29 else none
              else
                if k == 1203640 then some 11 else if k == 1203646 then some 15 else none
        else
          if k < 1219652 then
            if k < 1204037 then
              if k < 1203656 then
                if k == 1203650 then some 15 else none
              else
                if k == 1203656 then some 1 else if k == 1204027 then some 14 else none
            else
              if k < 1219642 then
                if k == 1204037 then some 6 else none
              else
                if k == 1219642 then some 16 else if k == 1219644 then some 16 else none
          else
            if k < 1219902 then
              if k < 1219654 then
                if k == 1219652 then some 29 else none
              else
                if k == 1219654 then some 29 else if k == 1219896 then some 11 else none
            else
              if k < 1219906 then
                if k == 1219902 then some 15 else none
              else
                if k == 1219906 then some 15 else if k == 1219912 then some 1 else none
    else
      if k < 1269188 then
        if k < 1236418 then
          if k < 1220420 then
            if k < 1220168 then
              if k < 1220158 then
                if k == 1220152 then some 11 else none
              else
                if k == 1220158 then some 15 else if k == 1220162 then some 15 else none
            else
              if k < 1220410 then
                if k == 1220168 then some 1 else none
              else
                if k == 1220410 then some 14 else if k == 1220412 then some 14 else none
          else
            if k < 1236037 then
              if k < 1220422 then
                if k == 1220420 then some 6 else none
              else
                if k == 1220422 then some 6 else if k == 1236027 then some 16 else none
            else
              if k < 1236408 then
                if k == 1236037 then some 29 else none
              else
                if k == 1236408 then some 11 else if k == 1236414 then some 15 else none
        else
          if k < 1252801 then
            if k < 1236805 then
              if k < 1236424 then
                if k == 1236418 then some 15 else none
              else
                if k == 1236424 then some 1 else if k == 1236795 then some 14 else none
            else
              if k < 1252672 then
                if k == 1236805 then some 6 else none
              else
                if k == 1252672 then some 15 else if k == 1252799 then some 15 else none
          else
            if k < 1269061 then
              if k < 1252928 then
                if k == 1252801 then some 15 else none
              else
                if k == 1252928 then some 15 else if k == 1269051 then some 24 else none
            else
              if k < 1269178 then
                if k == 1269061 then some 18 else none
              else
                if k == 1269178 then some 24 else if k == 1269180 then some 24 else none
      else
        if k < 1302077 then
          if k < 1285571 then
            if k < 1269317 then
              if k < 1269190 then
                if k == 1269188 then some 18 else none
              else
                if k == 1269190 then some 18 else if k == 1269307 then some 24 else none
            else
              if k < 1285184 then
                if k == 1269317 then some 18 else none
              else
                if k == 1285184 then some 28 else if k == 1285565 then some 24 else none
          else
            if k < 1301569 then
              if k < 1285952 then
                if k == 1285571 then some 18 else none
              else
                if k == 1285952 then some 30 else if k == 1301567 then some 28 else none
            else
              if k < 1301821 then
                if k == 1301569 then some 28 else none
              else
                if k == 1301821 then some 24 else if k == 1301827 then some 18 else none
        else
          if k < 1318339 then
            if k < 1302337 then
              if k < 1302083 then
                if k == 1302077 then some 24 else none
              else
                if k == 1302083 then some 18 else if k == 1302335 then some 30 else none
            else
              if k < 1317952 then
                if k == 1302337 then some 30 else none
              else
                if k == 1317952 then some 28 else if k == 1318333 then some 24 else none
          else
            if k < 1351103 then
              if k < 1318720 then
                if k == 1318339 then some 18 else none
              else
                if k == 1318720 then some 30 else if k == 1350976 then some 10 else none
            else
              if k < 1351105 then
                if k == 1351103 then some 10 else none
              else
                if k == 1351105 then some 10 else if k == 1351232 then some 10 else none

/-- The children of parent 3, listed. -/
def chData3 : List V :=
  [(-3, -1, 0), (-3, 0, -1), (-3, 0, 1), (-3, 1, 0), (-1, -3, 0), (-1, 0, -3), (-1, 0, 3), (-1, 3, 0),
    (0, -3, -1), (0, -3, 1), (0, -1, -3), (0, -1, 3), (0, 1, -3), (0, 1, 3), (0, 3, -1), (0, 3, 1),
    (1, -3, 0), (1, 0, -3), (1, 0, 3), (1, 3, 0), (3, -1, 0), (3, 0, -1), (3, 0, 1), (3, 1, 0),
    (-3, 4, -5), (-3, 5, -6), (-3, 5, -4), (-3, 6, -5), (-1, 2, -5), (-1, 5, -8), (-1, 5, -2), (-1, 8, -5),
    (0, 2, -6), (0, 2, -4), (0, 4, -8), (0, 4, -2), (0, 6, -8), (0, 6, -2), (0, 8, -6), (0, 8, -4),
    (1, 2, -5), (1, 5, -8), (1, 5, -2), (1, 8, -5), (3, 4, -5), (3, 5, -6), (3, 5, -4), (3, 6, -5),
    (-3, 4, 5), (-3, 5, 4), (-3, 5, 6), (-3, 6, 5), (-1, 2, 5), (-1, 5, 2), (-1, 5, 8), (-1, 8, 5),
    (0, 2, 4), (0, 2, 6), (0, 4, 2), (0, 4, 8), (0, 6, 2), (0, 6, 8), (0, 8, 4), (0, 8, 6),
    (1, 2, 5), (1, 5, 2), (1, 5, 8), (1, 8, 5), (3, 4, 5), (3, 5, 4), (3, 5, 6), (3, 6, 5),
    (-3, 9, 0), (-3, 10, -1), (-3, 10, 1), (-3, 11, 0), (-1, 7, 0), (-1, 10, -3), (-1, 10, 3), (-1, 13, 0),
    (0, 7, -1), (0, 7, 1), (0, 9, -3), (0, 9, 3), (0, 11, -3), (0, 11, 3), (0, 13, -1), (0, 13, 1),
    (1, 7, 0), (1, 10, -3), (1, 10, 3), (1, 13, 0), (3, 9, 0), (3, 10, -1), (3, 10, 1), (3, 11, 0),
    (2, -6, 0), (2, -5, -1), (2, -5, 1), (2, -4, 0), (4, -8, 0), (4, -5, -3), (4, -5, 3), (4, -2, 0),
    (5, -8, -1), (5, -8, 1), (5, -6, -3), (5, -6, 3), (5, -4, -3), (5, -4, 3), (5, -2, -1), (5, -2, 1),
    (6, -8, 0), (6, -5, -3), (6, -5, 3), (6, -2, 0), (8, -6, 0), (8, -5, -1), (8, -5, 1), (8, -4, 0),
    (2, 14, 0), (2, 15, -1), (2, 15, 1), (2, 16, 0), (4, 12, 0), (4, 15, -3), (4, 15, 3), (4, 18, 0),
    (5, 12, -1), (5, 12, 1), (5, 14, -3), (5, 14, 3), (5, 16, -3), (5, 16, 3), (5, 18, -1), (5, 18, 1),
    (6, 12, 0), (6, 15, -3), (6, 15, 3), (6, 18, 0), (8, 14, 0), (8, 15, -1), (8, 15, 1), (8, 16, 0),
    (7, -6, -5), (7, -5, -6), (7, -5, -4), (7, -4, -5), (9, -8, -5), (9, -5, -8), (9, -5, -2), (9, -2, -5),
    (10, -8, -6), (10, -8, -4), (10, -6, -8), (10, -6, -2), (10, -4, -8), (10, -4, -2), (10, -2, -6), (10, -2, -4),
    (11, -8, -5), (11, -5, -8), (11, -5, -2), (11, -2, -5), (13, -6, -5), (13, -5, -6), (13, -5, -4), (13, -4, -5),
    (7, -6, 5), (7, -5, 4), (7, -5, 6), (7, -4, 5), (9, -8, 5), (9, -5, 2), (9, -5, 8), (9, -2, 5),
    (10, -8, 4), (10, -8, 6), (10, -6, 2), (10, -6, 8), (10, -4, 2), (10, -4, 8), (10, -2, 4), (10, -2, 6),
    (11, -8, 5), (11, -5, 2), (11, -5, 8), (11, -2, 5), (13, -6, 5), (13, -5, 4), (13, -5, 6), (13, -4, 5),
    (7, 14, -5), (7, 15, -6), (7, 15, -4), (7, 16, -5), (9, 12, -5), (9, 15, -8), (9, 15, -2), (9, 18, -5),
    (10, 12, -6), (10, 12, -4), (10, 14, -8), (10, 14, -2), (10, 16, -8), (10, 16, -2), (10, 18, -6), (10, 18, -4),
    (11, 12, -5), (11, 15, -8), (11, 15, -2), (11, 18, -5), (13, 14, -5), (13, 15, -6), (13, 15, -4), (13, 16, -5),
    (7, 14, 5), (7, 15, 4), (7, 15, 6), (7, 16, 5), (9, 12, 5), (9, 15, 2), (9, 15, 8), (9, 18, 5),
    (10, 12, 4), (10, 12, 6), (10, 14, 2), (10, 14, 8), (10, 16, 2), (10, 16, 8), (10, 18, 4), (10, 18, 6),
    (11, 12, 5), (11, 15, 2), (11, 15, 8), (11, 18, 5), (13, 14, 5), (13, 15, 4), (13, 15, 6), (13, 16, 5),
    (12, -6, 0), (12, -5, -1), (12, -5, 1), (12, -4, 0), (14, -8, 0), (14, -5, -3), (14, -5, 3), (14, -2, 0),
    (15, -8, -1), (15, -8, 1), (15, -6, -3), (15, -6, 3), (15, -4, -3), (15, -4, 3), (15, -2, -1), (15, -2, 1),
    (16, -8, 0), (16, -5, -3), (16, -5, 3), (16, -2, 0), (18, -6, 0), (18, -5, -1), (18, -5, 1), (18, -4, 0),
    (12, 14, 0), (12, 15, -1), (12, 15, 1), (12, 16, 0), (14, 12, 0), (14, 15, -3), (14, 15, 3), (14, 18, 0),
    (15, 12, -1), (15, 12, 1), (15, 14, -3), (15, 14, 3), (15, 16, -3), (15, 16, 3), (15, 18, -1), (15, 18, 1),
    (16, 12, 0), (16, 15, -3), (16, 15, 3), (16, 18, 0), (18, 14, 0), (18, 15, -1), (18, 15, 1), (18, 16, 0),
    (17, -1, 0), (17, 0, -1), (17, 0, 1), (17, 1, 0), (19, -3, 0), (19, 0, -3), (19, 0, 3), (19, 3, 0),
    (20, -3, -1), (20, -3, 1), (20, -1, -3), (20, -1, 3), (20, 1, -3), (20, 1, 3), (20, 3, -1), (20, 3, 1),
    (21, -3, 0), (21, 0, -3), (21, 0, 3), (21, 3, 0), (23, -1, 0), (23, 0, -1), (23, 0, 1), (23, 1, 0),
    (17, 4, -5), (17, 5, -6), (17, 5, -4), (17, 6, -5), (19, 2, -5), (19, 5, -8), (19, 5, -2), (19, 8, -5),
    (20, 2, -6), (20, 2, -4), (20, 4, -8), (20, 4, -2), (20, 6, -8), (20, 6, -2), (20, 8, -6), (20, 8, -4),
    (21, 2, -5), (21, 5, -8), (21, 5, -2), (21, 8, -5), (23, 4, -5), (23, 5, -6), (23, 5, -4), (23, 6, -5),
    (17, 4, 5), (17, 5, 4), (17, 5, 6), (17, 6, 5), (19, 2, 5), (19, 5, 2), (19, 5, 8), (19, 8, 5),
    (20, 2, 4), (20, 2, 6), (20, 4, 2), (20, 4, 8), (20, 6, 2), (20, 6, 8), (20, 8, 4), (20, 8, 6),
    (21, 2, 5), (21, 5, 2), (21, 5, 8), (21, 8, 5), (23, 4, 5), (23, 5, 4), (23, 5, 6), (23, 6, 5),
    (17, 9, 0), (17, 10, -1), (17, 10, 1), (17, 11, 0), (19, 7, 0), (19, 10, -3), (19, 10, 3), (19, 13, 0),
    (20, 7, -1), (20, 7, 1), (20, 9, -3), (20, 9, 3), (20, 11, -3), (20, 11, 3), (20, 13, -1), (20, 13, 1),
    (21, 7, 0), (21, 10, -3), (21, 10, 3), (21, 13, 0), (23, 9, 0), (23, 10, -1), (23, 10, 1), (23, 11, 0)]

/-- Group number of a child of parent 3, by its key (decision tree). -/
def grp3 (k : Nat) : Option Nat :=
  if k < 1222202 then
    if k < 1106628 then
      if k < 1057592 then
        if k < 1041090 then
          if k < 1008832 then
            if k < 1008314 then
              if k < 1007808 then
                if k < 1007679 then
                  if k == 1007552 then some 50 else none
                else
                  if k == 1007679 then some 50 else if k == 1007681 then some 50 else none
              else
                if k < 1008187 then
                  if k == 1007808 then some 50 else none
                else
                  if k == 1008187 then some 47 else if k == 1008197 then some 40 else none
            else
              if k < 1008326 then
                if k < 1008316 then
                  if k == 1008314 then some 47 else none
                else
                  if k == 1008316 then some 47 else if k == 1008324 then some 40 else none
              else
                if k < 1008443 then
                  if k == 1008326 then some 40 else none
                else
                  if k == 1008443 then some 47 else if k == 1008453 then some 40 else none
          else
            if k < 1040451 then
              if k < 1009088 then
                if k < 1008959 then
                  if k == 1008832 then some 4 else none
                else
                  if k == 1008959 then some 4 else if k == 1008961 then some 4 else none
              else
                if k < 1040064 then
                  if k == 1009088 then some 4 else none
                else
                  if k == 1040064 then some 39 else if k == 1040445 then some 13 else none
            else
              if k < 1040832 then
                if k < 1040699 then
                  if k == 1040451 then some 14 else none
                else
                  if k == 1040699 then some 13 else if k == 1040709 then some 14 else none
              else
                if k < 1041080 then
                  if k == 1040832 then some 19 else none
                else
                  if k == 1041080 then some 59 else if k == 1041086 then some 19 else none
        else
          if k < 1056957 then
            if k < 1041731 then
              if k < 1041467 then
                if k < 1041096 then
                  if k == 1041090 then some 19 else none
                else
                  if k == 1041096 then some 21 else if k == 1041344 then some 19 else none
              else
                if k < 1041477 then
                  if k == 1041467 then some 27 else none
                else
                  if k == 1041477 then some 24 else if k == 1041725 then some 27 else none
            else
              if k < 1056449 then
                if k < 1042112 then
                  if k == 1041731 then some 24 else none
                else
                  if k == 1042112 then some 10 else if k == 1056447 then some 39 else none
              else
                if k < 1056701 then
                  if k == 1056449 then some 39 else none
                else
                  if k == 1056701 then some 13 else if k == 1056707 then some 14 else none
          else
            if k < 1057215 then
              if k < 1057084 then
                if k < 1056963 then
                  if k == 1056957 then some 13 else none
                else
                  if k == 1056963 then some 14 else if k == 1057082 then some 13 else none
              else
                if k < 1057092 then
                  if k == 1057084 then some 13 else none
                else
                  if k == 1057092 then some 14 else if k == 1057094 then some 14 else none
            else
              if k < 1057342 then
                if k < 1057217 then
                  if k == 1057215 then some 19 else none
                else
                  if k == 1057217 then some 19 else if k == 1057336 then some 59 else none
              else
                if k < 1057346 then
                  if k == 1057342 then some 19 else none
                else
                  if k == 1057346 then some 19 else if k == 1057352 then some 21 else none
      else
        if k < 1073858 then
          if k < 1058237 then
            if k < 1057850 then
              if k < 1057608 then
                if k < 1057598 then
                  if k == 1057592 then some 59 else none
                else
                  if k == 1057598 then some 19 else if k == 1057602 then some 19 else none
              else
                if k < 1057727 then
                  if k == 1057608 then some 21 else none
                else
                  if k == 1057727 then some 19 else if k == 1057729 then some 19 else none
            else
              if k < 1057862 then
                if k < 1057852 then
                  if k == 1057850 then some 27 else none
                else
                  if k == 1057852 then some 27 else if k == 1057860 then some 24 else none
              else
                if k < 1057981 then
                  if k == 1057862 then some 24 else none
                else
                  if k == 1057981 then some 27 else if k == 1057987 then some 24 else none
          else
            if k < 1073219 then
              if k < 1058497 then
                if k < 1058243 then
                  if k == 1058237 then some 27 else none
                else
                  if k == 1058243 then some 24 else if k == 1058495 then some 10 else none
              else
                if k < 1072832 then
                  if k == 1058497 then some 10 else none
                else
                  if k == 1072832 then some 39 else if k == 1073213 then some 13 else none
            else
              if k < 1073600 then
                if k < 1073467 then
                  if k == 1073219 then some 14 else none
                else
                  if k == 1073467 then some 13 else if k == 1073477 then some 14 else none
              else
                if k < 1073848 then
                  if k == 1073600 then some 19 else none
                else
                  if k == 1073848 then some 59 else if k == 1073854 then some 19 else none
        else
          if k < 1091392 then
            if k < 1074499 then
              if k < 1074235 then
                if k < 1073864 then
                  if k == 1073858 then some 19 else none
                else
                  if k == 1073864 then some 21 else if k == 1074112 then some 19 else none
              else
                if k < 1074245 then
                  if k == 1074235 then some 27 else none
                else
                  if k == 1074245 then some 24 else if k == 1074493 then some 27 else none
            else
              if k < 1088959 then
                if k < 1074880 then
                  if k == 1074499 then some 24 else none
                else
                  if k == 1074880 then some 10 else if k == 1088832 then some 39 else none
              else
                if k < 1088961 then
                  if k == 1088959 then some 39 else none
                else
                  if k == 1088961 then some 39 else if k == 1089088 then some 39 else none
          else
            if k < 1105985 then
              if k < 1091648 then
                if k < 1091519 then
                  if k == 1091392 then some 10 else none
                else
                  if k == 1091519 then some 10 else if k == 1091521 then some 10 else none
              else
                if k < 1105856 then
                  if k == 1091648 then some 10 else none
                else
                  if k == 1105856 then some 44 else if k == 1105983 then some 44 else none
            else
              if k < 1106501 then
                if k < 1106112 then
                  if k == 1105985 then some 44 else none
                else
                  if k == 1106112 then some 44 else if k == 1106491 then some 42 else none
              else
                if k < 1106618 then
                  if k == 1106501 then some 35 else none
                else
                  if k == 1106618 then some 42 else if k == 1106620 then some 42 else none
    else
      if k < 1173307 then
        if k < 1140287 then
          if k < 1123904 then
            if k < 1107265 then
              if k < 1106757 then
                if k < 1106630 then
                  if k == 1106628 then some 35 else none
                else
                  if k == 1106630 then some 35 else if k == 1106747 then some 42 else none
              else
                if k < 1107136 then
                  if k == 1106757 then some 35 else none
                else
                  if k == 1107136 then some 15 else if k == 1107263 then some 15 else none
            else
              if k < 1121725 then
                if k < 1107392 then
                  if k == 1107265 then some 15 else none
                else
                  if k == 1107392 then some 15 else if k == 1121344 then some 18 else none
              else
                if k < 1121731 then
                  if k == 1121725 then some 6 else none
                else
                  if k == 1121731 then some 45 else if k == 1122112 then some 44 else none
          else
            if k < 1137981 then
              if k < 1124672 then
                if k < 1124285 then
                  if k == 1123904 then some 15 else none
                else
                  if k == 1124285 then some 28 else if k == 1124291 then some 3 else none
              else
                if k < 1137727 then
                  if k == 1124672 then some 49 else none
                else
                  if k == 1137727 then some 18 else if k == 1137729 then some 18 else none
            else
              if k < 1138243 then
                if k < 1137987 then
                  if k == 1137981 then some 6 else none
                else
                  if k == 1137987 then some 45 else if k == 1138237 then some 6 else none
              else
                if k < 1138495 then
                  if k == 1138243 then some 45 else none
                else
                  if k == 1138495 then some 44 else if k == 1138497 then some 44 else none
        else
          if k < 1156672 then
            if k < 1141055 then
              if k < 1140547 then
                if k < 1140289 then
                  if k == 1140287 then some 15 else none
                else
                  if k == 1140289 then some 15 else if k == 1140541 then some 28 else none
              else
                if k < 1140797 then
                  if k == 1140547 then some 3 else none
                else
                  if k == 1140797 then some 28 else if k == 1140803 then some 3 else none
            else
              if k < 1154493 then
                if k < 1141057 then
                  if k == 1141055 then some 49 else none
                else
                  if k == 1141057 then some 49 else if k == 1154112 then some 18 else none
              else
                if k < 1154499 then
                  if k == 1154493 then some 6 else none
                else
                  if k == 1154499 then some 45 else if k == 1154880 then some 44 else none
          else
            if k < 1170874 then
              if k < 1157440 then
                if k < 1157053 then
                  if k == 1156672 then some 15 else none
                else
                  if k == 1157053 then some 28 else if k == 1157059 then some 3 else none
              else
                if k < 1170747 then
                  if k == 1157440 then some 49 else none
                else
                  if k == 1170747 then some 6 else if k == 1170757 then some 45 else none
            else
              if k < 1170886 then
                if k < 1170876 then
                  if k == 1170874 then some 6 else none
                else
                  if k == 1170876 then some 6 else if k == 1170884 then some 45 else none
              else
                if k < 1171003 then
                  if k == 1170886 then some 45 else none
                else
                  if k == 1171003 then some 6 else if k == 1171013 then some 45 else none
      else
        if k < 1205819 then
          if k < 1189696 then
            if k < 1173563 then
              if k < 1173436 then
                if k < 1173317 then
                  if k == 1173307 then some 28 else none
                else
                  if k == 1173317 then some 3 else if k == 1173434 then some 28 else none
              else
                if k < 1173444 then
                  if k == 1173436 then some 28 else none
                else
                  if k == 1173444 then some 3 else if k == 1173446 then some 3 else none
            else
              if k < 1187263 then
                if k < 1173573 then
                  if k == 1173563 then some 28 else none
                else
                  if k == 1173573 then some 3 else if k == 1187136 then some 11 else none
              else
                if k < 1187265 then
                  if k == 1187263 then some 11 else none
                else
                  if k == 1187265 then some 11 else if k == 1187392 then some 11 else none
          else
            if k < 1203640 then
              if k < 1189952 then
                if k < 1189823 then
                  if k == 1189696 then some 51 else none
                else
                  if k == 1189823 then some 51 else if k == 1189825 then some 51 else none
              else
                if k < 1203259 then
                  if k == 1189952 then some 51 else none
                else
                  if k == 1203259 then some 54 else if k == 1203269 then some 46 else none
            else
              if k < 1203656 then
                if k < 1203646 then
                  if k == 1203640 then some 8 else none
                else
                  if k == 1203646 then some 11 else if k == 1203650 then some 11 else none
              else
                if k < 1204027 then
                  if k == 1203656 then some 12 else none
                else
                  if k == 1204027 then some 9 else if k == 1204037 then some 2 else none
        else
          if k < 1219896 then
            if k < 1206587 then
              if k < 1206206 then
                if k < 1205829 then
                  if k == 1205819 then some 36 else none
                else
                  if k == 1205829 then some 17 else if k == 1206200 then some 26 else none
              else
                if k < 1206210 then
                  if k == 1206206 then some 51 else none
                else
                  if k == 1206210 then some 51 else if k == 1206216 then some 56 else none
            else
              if k < 1219644 then
                if k < 1206597 then
                  if k == 1206587 then some 55 else none
                else
                  if k == 1206597 then some 52 else if k == 1219642 then some 54 else none
              else
                if k < 1219652 then
                  if k == 1219644 then some 54 else none
                else
                  if k == 1219652 then some 46 else if k == 1219654 then some 46 else none
          else
            if k < 1220162 then
              if k < 1219912 then
                if k < 1219902 then
                  if k == 1219896 then some 8 else none
                else
                  if k == 1219902 then some 11 else if k == 1219906 then some 11 else none
              else
                if k < 1220152 then
                  if k == 1219912 then some 12 else none
                else
                  if k == 1220152 then some 8 else if k == 1220158 then some 11 else none
            else
              if k < 1220412 then
                if k < 1220168 then
                  if k == 1220162 then some 11 else none
                else
                  if k == 1220168 then some 12 else if k == 1220410 then some 9 else none
              else
                if k < 1220420 then
                  if k == 1220412 then some 9 else none
                else
                  if k == 1220420 then some 2 else if k == 1220422 then some 2 else none
  else
    if k < 1336004 then
      if k < 1271611 then
        if k < 1238587 then
          if k < 1222970 then
            if k < 1222466 then
              if k < 1222214 then
                if k < 1222204 then
                  if k == 1222202 then some 36 else none
                else
                  if k == 1222204 then some 36 else if k == 1222212 then some 17 else none
              else
                if k < 1222456 then
                  if k == 1222214 then some 17 else none
                else
                  if k == 1222456 then some 26 else if k == 1222462 then some 51 else none
            else
              if k < 1222718 then
                if k < 1222472 then
                  if k == 1222466 then some 51 else none
                else
                  if k == 1222472 then some 56 else if k == 1222712 then some 26 else none
              else
                if k < 1222722 then
                  if k == 1222718 then some 51 else none
                else
                  if k == 1222722 then some 51 else if k == 1222728 then some 56 else none
          else
            if k < 1236408 then
              if k < 1222982 then
                if k < 1222972 then
                  if k == 1222970 then some 55 else none
                else
                  if k == 1222972 then some 55 else if k == 1222980 then some 52 else none
              else
                if k < 1236027 then
                  if k == 1222982 then some 52 else none
                else
                  if k == 1236027 then some 54 else if k == 1236037 then some 46 else none
            else
              if k < 1236424 then
                if k < 1236414 then
                  if k == 1236408 then some 8 else none
                else
                  if k == 1236414 then some 11 else if k == 1236418 then some 11 else none
              else
                if k < 1236795 then
                  if k == 1236424 then some 12 else none
                else
                  if k == 1236795 then some 9 else if k == 1236805 then some 2 else none
        else
          if k < 1255232 then
            if k < 1239355 then
              if k < 1238974 then
                if k < 1238597 then
                  if k == 1238587 then some 36 else none
                else
                  if k == 1238597 then some 17 else if k == 1238968 then some 26 else none
              else
                if k < 1238978 then
                  if k == 1238974 then some 51 else none
                else
                  if k == 1238978 then some 51 else if k == 1238984 then some 56 else none
            else
              if k < 1252799 then
                if k < 1239365 then
                  if k == 1239355 then some 55 else none
                else
                  if k == 1239365 then some 52 else if k == 1252672 then some 11 else none
              else
                if k < 1252801 then
                  if k == 1252799 then some 11 else none
                else
                  if k == 1252801 then some 11 else if k == 1252928 then some 11 else none
          else
            if k < 1269178 then
              if k < 1255488 then
                if k < 1255359 then
                  if k == 1255232 then some 51 else none
                else
                  if k == 1255359 then some 51 else if k == 1255361 then some 51 else none
              else
                if k < 1269051 then
                  if k == 1255488 then some 51 else none
                else
                  if k == 1269051 then some 30 else if k == 1269061 then some 37 else none
            else
              if k < 1269190 then
                if k < 1269180 then
                  if k == 1269178 then some 30 else none
                else
                  if k == 1269180 then some 30 else if k == 1269188 then some 37 else none
              else
                if k < 1269307 then
                  if k == 1269190 then some 37 else none
                else
                  if k == 1269307 then some 30 else if k == 1269317 then some 37 else none
      else
        if k < 1304127 then
          if k < 1287744 then
            if k < 1271867 then
              if k < 1271740 then
                if k < 1271621 then
                  if k == 1271611 then some 16 else none
                else
                  if k == 1271621 then some 43 else if k == 1271738 then some 16 else none
              else
                if k < 1271748 then
                  if k == 1271740 then some 16 else none
                else
                  if k == 1271748 then some 43 else if k == 1271750 then some 43 else none
            else
              if k < 1285565 then
                if k < 1271877 then
                  if k == 1271867 then some 16 else none
                else
                  if k == 1271877 then some 43 else if k == 1285184 then some 57 else none
              else
                if k < 1285571 then
                  if k == 1285565 then some 30 else none
                else
                  if k == 1285571 then some 37 else if k == 1285952 then some 33 else none
          else
            if k < 1301821 then
              if k < 1288512 then
                if k < 1288125 then
                  if k == 1287744 then some 1 else none
                else
                  if k == 1288125 then some 16 else if k == 1288131 then some 43 else none
              else
                if k < 1301567 then
                  if k == 1288512 then some 23 else none
                else
                  if k == 1301567 then some 57 else if k == 1301569 then some 57 else none
            else
              if k < 1302083 then
                if k < 1301827 then
                  if k == 1301821 then some 30 else none
                else
                  if k == 1301827 then some 37 else if k == 1302077 then some 30 else none
              else
                if k < 1302335 then
                  if k == 1302083 then some 37 else none
                else
                  if k == 1302335 then some 33 else if k == 1302337 then some 33 else none
        else
          if k < 1320512 then
            if k < 1304895 then
              if k < 1304387 then
                if k < 1304129 then
                  if k == 1304127 then some 1 else none
                else
                  if k == 1304129 then some 1 else if k == 1304381 then some 16 else none
              else
                if k < 1304637 then
                  if k == 1304387 then some 43 else none
                else
                  if k == 1304637 then some 16 else if k == 1304643 then some 43 else none
            else
              if k < 1318333 then
                if k < 1304897 then
                  if k == 1304895 then some 23 else none
                else
                  if k == 1304897 then some 23 else if k == 1317952 then some 57 else none
              else
                if k < 1318339 then
                  if k == 1318333 then some 30 else none
                else
                  if k == 1318339 then some 37 else if k == 1318720 then some 33 else none
          else
            if k < 1335361 then
              if k < 1321280 then
                if k < 1320893 then
                  if k == 1320512 then some 1 else none
                else
                  if k == 1320893 then some 16 else if k == 1320899 then some 43 else none
              else
                if k < 1335232 then
                  if k == 1321280 then some 23 else none
                else
                  if k == 1335232 then some 33 else if k == 1335359 then some 33 else none
            else
              if k < 1335877 then
                if k < 1335488 then
                  if k == 1335361 then some 33 else none
                else
                  if k == 1335488 then some 33 else if k == 1335867 then some 41 else none
              else
                if k < 1335994 then
                  if k == 1335877 then some 32 else none
                else
                  if k == 1335994 then some 41 else if k == 1335996 then some 41 else none
    else
      if k < 1385272 then
        if k < 1368770 then
          if k < 1353536 then
            if k < 1336641 then
              if k < 1336133 then
                if k < 1336006 then
                  if k == 1336004 then some 32 else none
                else
                  if k == 1336006 then some 32 else if k == 1336123 then some 41 else none
              else
                if k < 1336512 then
                  if k == 1336133 then some 32 else none
                else
                  if k == 1336512 then some 1 else if k == 1336639 then some 1 else none
            else
              if k < 1351103 then
                if k < 1336768 then
                  if k == 1336641 then some 1 else none
                else
                  if k == 1336768 then some 1 else if k == 1350976 then some 48 else none
              else
                if k < 1351105 then
                  if k == 1351103 then some 48 else none
                else
                  if k == 1351105 then some 48 else if k == 1351232 then some 48 else none
          else
            if k < 1368131 then
              if k < 1353792 then
                if k < 1353663 then
                  if k == 1353536 then some 25 else none
                else
                  if k == 1353663 then some 25 else if k == 1353665 then some 25 else none
              else
                if k < 1367744 then
                  if k == 1353792 then some 25 else none
                else
                  if k == 1367744 then some 48 else if k == 1368125 then some 22 else none
            else
              if k < 1368512 then
                if k < 1368379 then
                  if k == 1368131 then some 34 else none
                else
                  if k == 1368379 then some 22 else if k == 1368389 then some 34 else none
              else
                if k < 1368760 then
                  if k == 1368512 then some 5 else none
                else
                  if k == 1368760 then some 58 else if k == 1368766 then some 5 else none
        else
          if k < 1384637 then
            if k < 1369411 then
              if k < 1369147 then
                if k < 1368776 then
                  if k == 1368770 then some 5 else none
                else
                  if k == 1368776 then some 29 else if k == 1369024 then some 5 else none
              else
                if k < 1369157 then
                  if k == 1369147 then some 20 else none
                else
                  if k == 1369157 then some 38 else if k == 1369405 then some 20 else none
            else
              if k < 1384129 then
                if k < 1369792 then
                  if k == 1369411 then some 38 else none
                else
                  if k == 1369792 then some 25 else if k == 1384127 then some 48 else none
              else
                if k < 1384381 then
                  if k == 1384129 then some 48 else none
                else
                  if k == 1384381 then some 22 else if k == 1384387 then some 34 else none
          else
            if k < 1384895 then
              if k < 1384764 then
                if k < 1384643 then
                  if k == 1384637 then some 22 else none
                else
                  if k == 1384643 then some 34 else if k == 1384762 then some 22 else none
              else
                if k < 1384772 then
                  if k == 1384764 then some 22 else none
                else
                  if k == 1384772 then some 34 else if k == 1384774 then some 34 else none
            else
              if k < 1385022 then
                if k < 1384897 then
                  if k == 1384895 then some 5 else none
                else
                  if k == 1384897 then some 5 else if k == 1385016 then some 58 else none
              else
                if k < 1385026 then
                  if k == 1385022 then some 5 else none
                else
                  if k == 1385026 then some 5 else if k == 1385032 then some 29 else none
      else
        if k < 1401538 then
          if k < 1385917 then
            if k < 1385530 then
              if k < 1385288 then
                if k < 1385278 then
                  if k == 1385272 then some 58 else none
                else
                  if k == 1385278 then some 5 else if k == 1385282 then some 5 else none
              else
                if k < 1385407 then
                  if k == 1385288 then some 29 else none
                else
                  if k == 1385407 then some 5 else if k == 1385409 then some 5 else none
            else
              if k < 1385542 then
                if k < 1385532 then
                  if k == 1385530 then some 20 else none
                else
                  if k == 1385532 then some 20 else if k == 1385540 then some 38 else none
              else
                if k < 1385661 then
                  if k == 1385542 then some 38 else none
                else
                  if k == 1385661 then some 20 else if k == 1385667 then some 38 else none
          else
            if k < 1400899 then
              if k < 1386177 then
                if k < 1385923 then
                  if k == 1385917 then some 20 else none
                else
                  if k == 1385923 then some 38 else if k == 1386175 then some 25 else none
              else
                if k < 1400512 then
                  if k == 1386177 then some 25 else none
                else
                  if k == 1400512 then some 48 else if k == 1400893 then some 22 else none
            else
              if k < 1401280 then
                if k < 1401147 then
                  if k == 1400899 then some 34 else none
                else
                  if k == 1401147 then some 22 else if k == 1401157 then some 34 else none
              else
                if k < 1401528 then
                  if k == 1401280 then some 5 else none
                else
                  if k == 1401528 then some 58 else if k == 1401534 then some 5 else none
        else
          if k < 1434171 then
            if k < 1402179 then
              if k < 1401915 then
                if k < 1401544 then
                  if k == 1401538 then some 5 else none
                else
                  if k == 1401544 then some 29 else if k == 1401792 then some 5 else none
              else
                if k < 1401925 then
                  if k == 1401915 then some 20 else none
                else
                  if k == 1401925 then some 38 else if k == 1402173 then some 20 else none
            else
              if k < 1433663 then
                if k < 1402560 then
                  if k == 1402179 then some 38 else none
                else
                  if k == 1402560 then some 25 else if k == 1433536 then some 53 else none
              else
                if k < 1433665 then
                  if k == 1433663 then some 53 else none
                else
                  if k == 1433665 then some 53 else if k == 1433792 then some 53 else none
          else
            if k < 1434427 then
              if k < 1434300 then
                if k < 1434181 then
                  if k == 1434171 then some 31 else none
                else
                  if k == 1434181 then some 7 else if k == 1434298 then some 31 else none
              else
                if k < 1434308 then
                  if k == 1434300 then some 31 else none
                else
                  if k == 1434308 then some 7 else if k == 1434310 then some 7 else none
            else
              if k < 1434943 then
                if k < 1434437 then
                  if k == 1434427 then some 31 else none
                else
                  if k == 1434437 then some 7 else if k == 1434816 then some 0 else none
              else
                if k < 1434945 then
                  if k == 1434943 then some 0 else none
                else
                  if k == 1434945 then some 0 else if k == 1435072 then some 0 else none

/-- Listed children per parent. -/
def chData : Nat → List V
  | 0 => chData0
  | 1 => chData1
  | 2 => chData2
  | _ => chData3

/-- Group lookup per parent. -/
def grp : Nat → Nat → Option Nat
  | 0, k => grp0 k
  | 1, k => grp1 k
  | 2, k => grp2 k
  | _, k => grp3 k

/-! ## The yes/no checks the kernel evaluates -/

def checkCh (p : Nat) : Bool := children (reps.getD p []) == chData p

def checkLink (p : Nat) : Bool := (chData p).all fun x => links.all fun l =>
  match grp p (key (add x l)) with
  | none => true
  | some g => grp p (key x) == some g

def checkGrp (p : Nat) : Bool := (chData p).all fun x =>
  match grp p (key x) with
  | none => false
  | some g => decide (g < ngrp p) && (grpOf p g).contains x

def checkImg (p : Nat) : Bool := (List.range (ngrp p)).all fun i => (grpOf p i).all fun x => grp p (key x) == some i

def checkSub (p : Nat) : Bool := (List.range (ngrp p)).all fun i => (grpOf p i).all fun x => (chData p).contains x

def checkLen (p : Nat) : Bool := (List.range (ngrp p)).all fun i => decide ((grpOf p i).length ≤ 16)

def checkAll (p : Nat) : Bool := checkCh p && checkLink p && checkGrp p && checkImg p && checkSub p && checkLen p

/-! ## Kernel evaluation -/

theorem checkAll_0 : checkAll 0 = true := by decide +kernel
theorem checkAll_1 : checkAll 1 = true := by decide +kernel
theorem checkAll_2 : checkAll 2 = true := by decide +kernel
theorem checkAll_3 : checkAll 3 = true := by decide +kernel

theorem checkAll_le (p : Nat) (hp : p ≤ 3) : checkAll p = true := by
  match p, hp with
  | 0, _ => exact checkAll_0
  | 1, _ => exact checkAll_1
  | 2, _ => exact checkAll_2
  | 3, _ => exact checkAll_3

/-! ## From "yes" to statements -/

section
variable (p : Nat) (hp : p ≤ 3)
include hp

theorem chData_eq : children (reps.getD p []) = chData p := by
  have h := checkAll_le p hp
  simp only [checkAll, Bool.and_eq_true] at h
  simpa [checkCh] using h.1.1.1.1.1

theorem img_sub : ∀ i < ngrp p, ∀ x ∈ grpOf p i, x ∈ chData p := by
  intro i hi x hx
  have h := checkAll_le p hp
  simp only [checkAll, Bool.and_eq_true] at h
  have h5 := h.1.2
  simp only [checkSub, List.all_eq_true, List.mem_range] at h5
  simpa using h5 i hi x hx

theorem img_grp : ∀ i < ngrp p, ∀ x ∈ grpOf p i, grp p (key x) = some i := by
  intro i hi x hx
  have h := checkAll_le p hp
  simp only [checkAll, Bool.and_eq_true] at h
  have h4 := h.1.1.2
  simp only [checkImg, List.all_eq_true, List.mem_range] at h4
  simpa using h4 i hi x hx

theorem cover : ∀ x ∈ chData p, ∃ g, g < ngrp p ∧ grp p (key x) = some g ∧ x ∈ grpOf p g := by
  intro x hx
  have h := checkAll_le p hp
  simp only [checkAll, Bool.and_eq_true] at h
  have h3 := h.1.1.1.2
  simp only [checkGrp, List.all_eq_true] at h3
  have hx3 := h3 x hx
  cases hk : grp p (key x) with
  | none => rw [hk] at hx3; simp at hx3
  | some g =>
    rw [hk] at hx3
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at hx3
    exact ⟨g, hx3.1, rfl, hx3.2⟩

theorem closed : ∀ i < ngrp p, ∀ x ∈ grpOf p i, ∀ l ∈ links, add x l ∈ chData p → add x l ∈ grpOf p i := by
  intro i hi x hx l hl hy
  have h := checkAll_le p hp
  simp only [checkAll, Bool.and_eq_true] at h
  have h2 := h.1.1.1.1.2
  simp only [checkLink, List.all_eq_true] at h2
  obtain ⟨g, _, hg, hyg⟩ := cover p hp (add x l) hy
  have hl2 := h2 x (img_sub p hp i hi x hx) l hl
  rw [hg] at hl2
  have hxi := img_grp p hp i hi x hx
  rw [hxi] at hl2
  simp at hl2
  subst hl2
  exact hyg

theorem img_length : ∀ i < ngrp p, (grpOf p i).length ≤ 16 := by
  intro i hi
  have h := checkAll_le p hp
  simp only [checkAll, Bool.and_eq_true] at h
  have h6 := h.2
  simp only [checkLen, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h6
  exact h6 i hi

end

end BFormation.DustK
