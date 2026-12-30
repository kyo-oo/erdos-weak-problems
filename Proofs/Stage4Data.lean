import Proofs.Stage3

/- Fourth stage, data: the face progressions and the allowed residues for the
    modulus 38798760 = 9240 * 13 * 17 * 19.

   A family f carries a shift a, the odd part cp of its layer c = 2^j * cp
   and the power twoK = 2^((j+5)/2). Its certificate at a residue r is

     r + a = 0 (mod twoK),   r + 4c = 0 (mod a),   r (r + a) = 0 (mod cp),

   and for a base class s it holds along arithmetic progressions of the
   index: (f, P, k) means that it holds at s + 9240 * i for every i with
   i = k (mod P). A progression of period 13, 17 or 19 is a face of the box
   of indices, and the records store every face progression in the cell of
   its residue:

     f13, f17, f19 : the face progressions, indexed by the residue modulo 13,
                     17 and 19 (at most one progression per cell).

   The Boolean lists a13, a17, a19 hold the allowed residues modulo 13, 17
   and 19 of the base class.

   The enumeration of the fourth stage shows that every index below 4199
   lies in a face progression or has all three residues allowed. -/

namespace Nine.Stage4Data
open Nine.Cover

/-- A family with its shift, its layer and the power of two of its certificate. -/
structure Fam4 where
  a : Nat
  cp : Nat
  j : Nat
  c : Nat
  twoK : Nat
  deriving DecidableEq

/-- A progression of indices: the family f holds at every index i with
    i = k (mod P). -/
structure Prog4 where
  f : Fam4
  P : Nat
  k : Nat
  deriving DecidableEq

/-- The record of one base class. -/
structure Class4 where
  s : Nat
  f13 : List (List Prog4)
  f17 : List (List Prog4)
  f19 : List (List Prog4)
  a13 : List Bool
  a17 : List Bool
  a19 : List Bool
  deriving DecidableEq

-- The thirty six class records.
set_option maxRecDepth 400000 in
def class0 : Class4 :=
  { s := 1,
    f13 := [[], [{ f := { a := 15, cp := 13, j := 1, c := 26, twoK := 8 }, P := 13, k := 1 }], [], [{ f := { a := 39, cp := 1, j := 1, c := 2, twoK := 8 }, P := 13, k := 3 }], [], [], [], [{ f := { a := 39, cp := 5, j := 0, c := 5, twoK := 4 }, P := 13, k := 7 }], [], [{ f := { a := 15, cp := 13, j := 1, c := 26, twoK := 8 }, P := 13, k := 9 }], [], [], []],
    f17 := [[], [{ f := { a := 7, cp := 17, j := 2, c := 68, twoK := 8 }, P := 17, k := 1 }], [], [], [{ f := { a := 119, cp := 3, j := 2, c := 12, twoK := 8 }, P := 17, k := 4 }], [], [], [], [], [{ f := { a := 3, cp := 17, j := 0, c := 17, twoK := 4 }, P := 17, k := 9 }], [], [], [], [], [], [{ f := { a := 3, cp := 17, j := 0, c := 17, twoK := 4 }, P := 17, k := 15 }], []],
    f19 := [[], [], [], [{ f := { a := 19, cp := 19, j := 0, c := 19, twoK := 4 }, P := 19, k := 3 }], [], [{ f := { a := 7, cp := 19, j := 0, c := 19, twoK := 4 }, P := 19, k := 5 }], [{ f := { a := 19, cp := 5, j := 0, c := 5, twoK := 4 }, P := 19, k := 6 }], [], [], [], [], [], [], [], [], [{ f := { a := 19, cp := 1, j := 0, c := 1, twoK := 4 }, P := 19, k := 15 }], [], [{ f := { a := 11, cp := 19, j := 0, c := 19, twoK := 4 }, P := 19, k := 17 }], [{ f := { a := 95, cp := 3, j := 1, c := 6, twoK := 8 }, P := 19, k := 18 }]],
    a13 := [true, false, true, false, true, true, true, false, true, false, true, true, true],
    a17 := [true, false, true, true, false, true, true, true, true, false, true, true, true, true, true, false, true],
    a19 := [true, true, true, false, true, false, false, true, true, true, true, true, true, true, true, false, true, false, false] }

set_option maxRecDepth 400000 in
def class1 : Class4 :=
  { s := 169,
    f13 := [[{ f := { a := 39, cp := 13, j := 1, c := 26, twoK := 8 }, P := 13, k := 0 }], [], [], [], [], [], [], [{ f := { a := 39, cp := 1, j := 1, c := 2, twoK := 8 }, P := 13, k := 7 }], [{ f := { a := 11, cp := 65, j := 0, c := 65, twoK := 4 }, P := 13, k := 8 }], [], [], [{ f := { a := 7, cp := 13, j := 1, c := 26, twoK := 8 }, P := 13, k := 11 }], []],
    f17 := [[], [], [{ f := { a := 3, cp := 17, j := 0, c := 17, twoK := 4 }, P := 17, k := 2 }], [], [], [{ f := { a := 7, cp := 17, j := 2, c := 68, twoK := 8 }, P := 17, k := 5 }], [], [], [{ f := { a := 119, cp := 3, j := 2, c := 12, twoK := 8 }, P := 17, k := 8 }], [], [], [], [], [{ f := { a := 3, cp := 17, j := 0, c := 17, twoK := 4 }, P := 17, k := 13 }], [], [], [{ f := { a := 51, cp := 11, j := 0, c := 11, twoK := 4 }, P := 17, k := 16 }]],
    f19 := [[], [], [], [], [{ f := { a := 95, cp := 1, j := 2, c := 4, twoK := 8 }, P := 19, k := 4 }], [], [{ f := { a := 19, cp := 1, j := 0, c := 1, twoK := 4 }, P := 19, k := 6 }], [], [{ f := { a := 11, cp := 285, j := 0, c := 285, twoK := 4 }, P := 19, k := 8 }], [{ f := { a := 95, cp := 11, j := 2, c := 44, twoK := 8 }, P := 19, k := 9 }], [], [], [], [{ f := { a := 19, cp := 19, j := 0, c := 19, twoK := 4 }, P := 19, k := 13 }], [], [{ f := { a := 7, cp := 19, j := 0, c := 19, twoK := 4 }, P := 19, k := 15 }], [], [], []],
    a13 := [false, true, true, true, true, true, true, false, false, true, true, false, true],
    a17 := [true, true, false, true, true, false, true, true, false, true, true, true, true, false, true, true, false],
    a19 := [true, true, true, true, false, true, false, true, false, false, true, true, true, false, true, false, true, true, true] }

set_option maxRecDepth 400000 in
def class2 : Class4 :=
  { s := 289,
    f13 := [[], [{ f := { a := 39, cp := 13, j := 1, c := 26, twoK := 8 }, P := 13, k := 1 }], [], [], [], [], [], [], [{ f := { a := 39, cp := 1, j := 1, c := 2, twoK := 8 }, P := 13, k := 8 }], [{ f := { a := 11, cp := 13, j := 0, c := 13, twoK := 4 }, P := 13, k := 9 }], [], [], [{ f := { a := 7, cp := 13, j := 2, c := 52, twoK := 8 }, P := 13, k := 12 }]],
    f17 := [[{ f := { a := 3, cp := 17, j := 0, c := 17, twoK := 4 }, P := 17, k := 0 }], [], [], [{ f := { a := 7, cp := 17, j := 0, c := 17, twoK := 4 }, P := 17, k := 3 }], [], [], [], [], [], [], [{ f := { a := 119, cp := 3, j := 0, c := 3, twoK := 4 }, P := 17, k := 10 }], [{ f := { a := 3, cp := 17, j := 0, c := 17, twoK := 4 }, P := 17, k := 11 }], [{ f := { a := 11, cp := 255, j := 0, c := 255, twoK := 4 }, P := 17, k := 12 }], [], [], [], []],
    f19 := [[], [{ f := { a := 19, cp := 7, j := 0, c := 7, twoK := 4 }, P := 19, k := 1 }], [], [{ f := { a := 95, cp := 1, j := 2, c := 4, twoK := 8 }, P := 19, k := 3 }], [], [{ f := { a := 19, cp := 1, j := 0, c := 1, twoK := 4 }, P := 19, k := 5 }], [], [{ f := { a := 11, cp := 57, j := 0, c := 57, twoK := 4 }, P := 19, k := 7 }], [], [], [], [{ f := { a := 19, cp := 11, j := 0, c := 11, twoK := 4 }, P := 19, k := 11 }], [{ f := { a := 19, cp := 19, j := 0, c := 19, twoK := 4 }, P := 19, k := 12 }], [], [{ f := { a := 7, cp := 19, j := 1, c := 38, twoK := 8 }, P := 19, k := 14 }], [], [], [], []],
    a13 := [true, false, true, true, true, true, true, true, false, false, true, true, false],
    a17 := [false, true, true, false, true, true, true, true, true, true, false, false, false, true, true, true, true],
    a19 := [true, false, true, false, true, false, true, false, true, true, true, false, false, true, false, true, true, true, true] }

set_option maxRecDepth 400000 in
def class3 : Class4 :=
  { s := 361,
    f13 := [[], [], [], [], [{ f := { a := 15, cp := 13, j := 1, c := 26, twoK := 8 }, P := 13, k := 4 }], [], [{ f := { a := 39, cp := 1, j := 1, c := 2, twoK := 8 }, P := 13, k := 6 }], [{ f := { a := 455, cp := 3, j := 1, c := 6, twoK := 8 }, P := 13, k := 7 }], [], [], [{ f := { a := 39, cp := 5, j := 0, c := 5, twoK := 4 }, P := 13, k := 10 }], [], [{ f := { a := 15, cp := 13, j := 1, c := 26, twoK := 8 }, P := 13, k := 12 }]],
    f17 := [[], [], [{ f := { a := 119, cp := 5, j := 2, c := 20, twoK := 8 }, P := 17, k := 2 }], [{ f := { a := 3, cp := 17, j := 0, c := 17, twoK := 4 }, P := 17, k := 3 }], [{ f := { a := 11, cp := 17, j := 0, c := 17, twoK := 4 }, P := 17, k := 4 }], [], [{ f := { a := 255, cp := 11, j := 0, c := 11, twoK := 4 }, P := 17, k := 6 }], [], [], [{ f := { a := 3, cp := 17, j := 0, c := 17, twoK := 4 }, P := 17, k := 9 }], [], [], [{ f := { a := 7, cp := 17, j := 1, c := 34, twoK := 8 }, P := 17, k := 12 }], [], [], [], []],
    f19 := [[{ f := { a := 19, cp := 19, j := 0, c := 19, twoK := 4 }, P := 19, k := 0 }], [], [{ f := { a := 7, cp := 19, j := 2, c := 76, twoK := 8 }, P := 19, k := 2 }], [{ f := { a := 19, cp := 5, j := 0, c := 5, twoK := 4 }, P := 19, k := 3 }], [], [], [], [], [], [], [], [], [{ f := { a := 19, cp := 1, j := 0, c := 1, twoK := 4 }, P := 19, k := 12 }], [], [], [{ f := { a := 95, cp := 3, j := 1, c := 6, twoK := 8 }, P := 19, k := 15 }], [], [], []],
    a13 := [true, true, true, true, false, true, false, false, true, true, false, true, false],
    a17 := [true, true, false, false, false, true, false, true, true, false, true, true, false, true, true, true, true],
    a19 := [false, true, false, false, true, true, true, true, true, true, true, true, false, true, true, false, true, true, true] }

set_option maxRecDepth 400000 in
def class4 : Class4 :=
  { s := 529,
    f13 := [[], [{ f := { a := 7, cp := 13, j := 0, c := 13, twoK := 4 }, P := 13, k := 1 }], [], [{ f := { a := 39, cp := 13, j := 1, c := 26, twoK := 8 }, P := 13, k := 3 }], [], [], [], [], [], [], [{ f := { a := 39, cp := 1, j := 1, c := 2, twoK := 8 }, P := 13, k := 10 }], [{ f := { a := 11, cp := 195, j := 0, c := 195, twoK := 4 }, P := 13, k := 11 }], []],
    f17 := [[], [], [], [{ f := { a := 255, cp := 7, j := 1, c := 14, twoK := 8 }, P := 17, k := 3 }], [], [], [], [{ f := { a := 3, cp := 17, j := 0, c := 17, twoK := 4 }, P := 17, k := 7 }], [{ f := { a := 11, cp := 85, j := 0, c := 85, twoK := 4 }, P := 17, k := 8 }], [], [], [], [], [{ f := { a := 3, cp := 17, j := 0, c := 17, twoK := 4 }, P := 17, k := 13 }], [], [], [{ f := { a := 7, cp := 17, j := 1, c := 34, twoK := 8 }, P := 17, k := 16 }]],
    f19 := [[], [{ f := { a := 95, cp := 1, j := 2, c := 4, twoK := 8 }, P := 19, k := 1 }], [], [{ f := { a := 19, cp := 1, j := 0, c := 1, twoK := 4 }, P := 19, k := 3 }], [{ f := { a := 55, cp := 19, j := 0, c := 19, twoK := 4 }, P := 19, k := 4 }], [{ f := { a := 11, cp := 19, j := 0, c := 19, twoK := 4 }, P := 19, k := 5 }], [], [], [], [], [{ f := { a := 19, cp := 19, j := 0, c := 19, twoK := 4 }, P := 19, k := 10 }], [], [{ f := { a := 7, cp := 19, j := 2, c := 76, twoK := 8 }, P := 19, k := 12 }], [], [], [], [], [], []],
    a13 := [true, false, true, false, true, true, true, true, true, true, false, false, true],
    a17 := [true, true, true, false, true, true, true, false, false, true, true, true, true, false, true, true, false],
    a19 := [true, false, true, false, false, false, true, true, true, true, false, true, false, true, true, true, true, true, true] }

set_option maxRecDepth 400000 in
def class5 : Class4 :=
  { s := 841,
    f13 := [[], [{ f := { a := 39, cp := 5, j := 0, c := 5, twoK := 4 }, P := 13, k := 1 }], [], [{ f := { a := 15, cp := 13, j := 1, c := 26, twoK := 8 }, P := 13, k := 3 }], [], [], [], [], [{ f := { a := 15, cp := 13, j := 1, c := 26, twoK := 8 }, P := 13, k := 8 }], [{ f := { a := 39, cp := 11, j := 0, c := 11, twoK := 4 }, P := 13, k := 9 }], [{ f := { a := 39, cp := 1, j := 1, c := 2, twoK := 8 }, P := 13, k := 10 }], [{ f := { a := 39, cp := 55, j := 1, c := 110, twoK := 8 }, P := 13, k := 11 }], []],
    f17 := [[], [{ f := { a := 3, cp := 17, j := 0, c := 17, twoK := 4 }, P := 17, k := 1 }], [], [], [{ f := { a := 7, cp := 17, j := 2, c := 68, twoK := 8 }, P := 17, k := 4 }], [], [], [{ f := { a := 119, cp := 3, j := 2, c := 12, twoK := 8 }, P := 17, k := 7 }], [], [], [], [], [{ f := { a := 3, cp := 17, j := 0, c := 17, twoK := 4 }, P := 17, k := 12 }], [{ f := { a := 11, cp := 51, j := 0, c := 51, twoK := 4 }, P := 17, k := 13 }], [], [], []],
    f19 := [[], [], [], [], [], [], [], [], [{ f := { a := 19, cp := 1, j := 0, c := 1, twoK := 4 }, P := 19, k := 8 }], [], [], [{ f := { a := 95, cp := 3, j := 1, c := 6, twoK := 8 }, P := 19, k := 11 }], [], [], [], [{ f := { a := 19, cp := 19, j := 0, c := 19, twoK := 4 }, P := 19, k := 15 }], [], [{ f := { a := 7, cp := 19, j := 0, c := 19, twoK := 4 }, P := 19, k := 17 }], [{ f := { a := 19, cp := 5, j := 0, c := 5, twoK := 4 }, P := 19, k := 18 }]],
    a13 := [true, false, true, false, true, true, true, true, false, false, false, false, true],
    a17 := [true, false, true, true, false, true, true, false, true, true, true, true, false, false, true, true, true],
    a19 := [true, true, true, true, true, true, true, true, false, true, true, false, true, true, true, false, true, false, false] }

set_option maxRecDepth 400000 in
def class6 : Class4 :=
  { s := 961,
    f13 := [[], [], [{ f := { a := 39, cp := 5, j := 0, c := 5, twoK := 4 }, P := 13, k := 2 }], [], [{ f := { a := 15, cp := 13, j := 1, c := 26, twoK := 8 }, P := 13, k := 4 }], [], [], [], [], [{ f := { a := 15, cp := 13, j := 1, c := 26, twoK := 8 }, P := 13, k := 9 }], [], [{ f := { a := 39, cp := 1, j := 1, c := 2, twoK := 8 }, P := 13, k := 11 }], []],
    f17 := [[], [], [{ f := { a := 7, cp := 17, j := 0, c := 17, twoK := 4 }, P := 17, k := 2 }], [], [{ f := { a := 119, cp := 5, j := 1, c := 10, twoK := 8 }, P := 17, k := 4 }], [], [], [], [], [{ f := { a := 119, cp := 3, j := 0, c := 3, twoK := 4 }, P := 17, k := 9 }], [{ f := { a := 3, cp := 17, j := 0, c := 17, twoK := 4 }, P := 17, k := 10 }], [], [], [{ f := { a := 51, cp := 11, j := 0, c := 11, twoK := 4 }, P := 17, k := 13 }], [], [], [{ f := { a := 3, cp := 17, j := 0, c := 17, twoK := 4 }, P := 17, k := 16 }]],
    f19 := [[], [], [], [{ f := { a := 19, cp := 7, j := 0, c := 7, twoK := 4 }, P := 19, k := 3 }], [], [], [], [{ f := { a := 19, cp := 1, j := 0, c := 1, twoK := 4 }, P := 19, k := 7 }], [{ f := { a := 55, cp := 19, j := 2, c := 76, twoK := 8 }, P := 19, k := 8 }], [], [{ f := { a := 95, cp := 3, j := 1, c := 6, twoK := 8 }, P := 19, k := 10 }], [], [], [{ f := { a := 95, cp := 11, j := 0, c := 11, twoK := 4 }, P := 19, k := 13 }], [{ f := { a := 19, cp := 19, j := 0, c := 19, twoK := 4 }, P := 19, k := 14 }], [], [{ f := { a := 7, cp := 19, j := 1, c := 38, twoK := 8 }, P := 19, k := 16 }], [{ f := { a := 19, cp := 5, j := 0, c := 5, twoK := 4 }, P := 19, k := 17 }], []],
    a13 := [true, true, false, true, false, true, true, true, true, false, true, false, true],
    a17 := [true, true, false, true, false, true, true, true, true, false, false, true, true, false, true, true, false],
    a19 := [true, true, true, false, true, true, true, false, false, true, false, true, true, false, false, true, false, false, true] }

set_option maxRecDepth 400000 in
def class7 : Class4 :=
  { s := 1201,
    f13 := [[{ f := { a := 39, cp := 1, j := 1, c := 2, twoK := 8 }, P := 13, k := 0 }], [{ f := { a := 455, cp := 3, j := 1, c := 6, twoK := 8 }, P := 13, k := 1 }], [], [], [{ f := { a := 39, cp := 5, j := 0, c := 5, twoK := 4 }, P := 13, k := 4 }], [], [{ f := { a := 15, cp := 13, j := 1, c := 26, twoK := 8 }, P := 13, k := 6 }], [], [], [], [], [{ f := { a := 15, cp := 13, j := 1, c := 26, twoK := 8 }, P := 13, k := 11 }], []],
    f17 := [[], [], [], [], [], [{ f := { a := 119, cp := 5, j := 2, c := 20, twoK := 8 }, P := 17, k := 5 }], [{ f := { a := 3, cp := 17, j := 0, c := 17, twoK := 4 }, P := 17, k := 6 }], [], [], [], [{ f := { a := 119, cp := 33, j := 2, c := 132, twoK := 8 }, P := 17, k := 10 }], [], [{ f := { a := 3, cp := 17, j := 0, c := 17, twoK := 4 }, P := 17, k := 12 }], [], [{ f := { a := 119, cp := 55, j := 0, c := 55, twoK := 4 }, P := 17, k := 14 }], [{ f := { a := 7, cp := 17, j := 1, c := 34, twoK := 8 }, P := 17, k := 15 }], []],
    f19 := [[], [], [], [], [], [{ f := { a := 19, cp := 1, j := 0, c := 1, twoK := 4 }, P := 19, k := 5 }], [], [], [{ f := { a := 95, cp := 3, j := 1, c := 6, twoK := 8 }, P := 19, k := 8 }], [], [], [], [{ f := { a := 19, cp := 19, j := 0, c := 19, twoK := 4 }, P := 19, k := 12 }], [], [{ f := { a := 7, cp := 19, j := 2, c := 76, twoK := 8 }, P := 19, k := 14 }], [{ f := { a := 19, cp := 5, j := 0, c := 5, twoK := 4 }, P := 19, k := 15 }], [], [], []],
    a13 := [false, false, true, true, false, true, false, true, true, true, true, false, true],
    a17 := [true, true, true, true, true, false, false, true, true, true, false, true, false, true, false, false, true],
    a19 := [true, true, true, true, true, false, true, true, false, true, true, true, false, true, false, false, true, true, true] }

set_option maxRecDepth 400000 in
def class8 : Class4 :=
  { s := 1369,
    f13 := [[], [], [{ f := { a := 143, cp := 7, j := 0, c := 7, twoK := 4 }, P := 13, k := 2 }], [{ f := { a := 39, cp := 11, j := 0, c := 11, twoK := 4 }, P := 13, k := 3 }], [{ f := { a := 39, cp := 1, j := 1, c := 2, twoK := 8 }, P := 13, k := 4 }], [{ f := { a := 143, cp := 21, j := 2, c := 84, twoK := 8 }, P := 13, k := 5 }], [], [], [{ f := { a := 7, cp := 13, j := 0, c := 13, twoK := 4 }, P := 13, k := 8 }], [], [{ f := { a := 39, cp := 13, j := 1, c := 26, twoK := 8 }, P := 13, k := 10 }], [], []],
    f17 := [[], [], [{ f := { a := 7, cp := 17, j := 1, c := 34, twoK := 8 }, P := 17, k := 2 }], [], [], [], [{ f := { a := 255, cp := 7, j := 1, c := 14, twoK := 8 }, P := 17, k := 6 }], [], [], [], [{ f := { a := 3, cp := 17, j := 0, c := 17, twoK := 4 }, P := 17, k := 10 }], [{ f := { a := 11, cp := 51, j := 0, c := 51, twoK := 4 }, P := 17, k := 11 }], [], [], [], [], [{ f := { a := 3, cp := 17, j := 0, c := 17, twoK := 4 }, P := 17, k := 16 }]],
    f19 := [[], [], [], [{ f := { a := 19, cp := 19, j := 0, c := 19, twoK := 4 }, P := 19, k := 3 }], [], [{ f := { a := 7, cp := 19, j := 2, c := 76, twoK := 8 }, P := 19, k := 5 }], [], [], [], [], [], [], [], [{ f := { a := 95, cp := 1, j := 2, c := 4, twoK := 8 }, P := 19, k := 13 }], [], [{ f := { a := 19, cp := 1, j := 0, c := 1, twoK := 4 }, P := 19, k := 15 }], [], [{ f := { a := 11, cp := 95, j := 0, c := 95, twoK := 4 }, P := 19, k := 17 }], []],
    a13 := [true, true, false, false, false, false, true, true, false, true, false, true, true],
    a17 := [true, true, false, true, true, true, false, true, true, true, false, false, true, true, true, true, false],
    a19 := [true, true, true, false, true, false, true, true, true, true, true, true, true, false, true, false, true, false, true] }

set_option maxRecDepth 400000 in
def class9 : Class4 :=
  { s := 1681,
    f13 := [[], [], [{ f := { a := 15, cp := 13, j := 1, c := 26, twoK := 8 }, P := 13, k := 2 }], [], [{ f := { a := 39, cp := 1, j := 1, c := 2, twoK := 8 }, P := 13, k := 4 }], [{ f := { a := 11, cp := 39, j := 0, c := 39, twoK := 4 }, P := 13, k := 5 }], [], [], [{ f := { a := 39, cp := 5, j := 0, c := 5, twoK := 4 }, P := 13, k := 8 }], [], [{ f := { a := 15, cp := 13, j := 1, c := 26, twoK := 8 }, P := 13, k := 10 }], [], []],
    f17 := [[], [{ f := { a := 255, cp := 11, j := 0, c := 11, twoK := 4 }, P := 17, k := 1 }], [], [], [{ f := { a := 3, cp := 17, j := 0, c := 17, twoK := 4 }, P := 17, k := 4 }], [], [], [{ f := { a := 7, cp := 17, j := 2, c := 68, twoK := 8 }, P := 17, k := 7 }], [], [], [{ f := { a := 119, cp := 3, j := 2, c := 12, twoK := 8 }, P := 17, k := 10 }], [], [], [], [], [{ f := { a := 3, cp := 17, j := 0, c := 17, twoK := 4 }, P := 17, k := 15 }], [{ f := { a := 11, cp := 17, j := 0, c := 17, twoK := 4 }, P := 17, k := 16 }]],
    f19 := [[], [{ f := { a := 19, cp := 1, j := 0, c := 1, twoK := 4 }, P := 19, k := 1 }], [], [], [{ f := { a := 95, cp := 3, j := 1, c := 6, twoK := 8 }, P := 19, k := 4 }], [], [], [], [{ f := { a := 19, cp := 19, j := 0, c := 19, twoK := 4 }, P := 19, k := 8 }], [], [{ f := { a := 7, cp := 19, j := 0, c := 19, twoK := 4 }, P := 19, k := 10 }], [{ f := { a := 19, cp := 5, j := 0, c := 5, twoK := 4 }, P := 19, k := 11 }], [], [], [], [], [], [], []],
    a13 := [true, true, false, true, false, false, true, true, false, true, false, true, true],
    a17 := [true, false, true, true, false, true, true, false, true, true, false, true, true, true, true, false, false],
    a19 := [true, false, true, true, false, true, true, true, false, true, false, false, true, true, true, true, true, true, true] }

set_option maxRecDepth 400000 in
def class10 : Class4 :=
  { s := 1849,
    f13 := [[], [{ f := { a := 39, cp := 13, j := 1, c := 26, twoK := 8 }, P := 13, k := 1 }], [], [], [], [], [], [], [{ f := { a := 39, cp := 1, j := 1, c := 2, twoK := 8 }, P := 13, k := 8 }], [{ f := { a := 11, cp := 195, j := 0, c := 195, twoK := 4 }, P := 13, k := 9 }], [], [], [{ f := { a := 7, cp := 13, j := 1, c := 26, twoK := 8 }, P := 13, k := 12 }]],
    f17 := [[], [], [{ f := { a := 3, cp := 17, j := 0, c := 17, twoK := 4 }, P := 17, k := 2 }], [{ f := { a := 11, cp := 85, j := 0, c := 85, twoK := 4 }, P := 17, k := 3 }], [], [], [], [], [{ f := { a := 3, cp := 17, j := 0, c := 17, twoK := 4 }, P := 17, k := 8 }], [], [], [{ f := { a := 7, cp := 17, j := 2, c := 68, twoK := 8 }, P := 17, k := 11 }], [], [], [{ f := { a := 119, cp := 3, j := 2, c := 12, twoK := 8 }, P := 17, k := 14 }], [], []],
    f19 := [[], [{ f := { a := 7, cp := 19, j := 0, c := 19, twoK := 4 }, P := 19, k := 1 }], [], [], [], [], [], [], [], [{ f := { a := 95, cp := 1, j := 2, c := 4, twoK := 8 }, P := 19, k := 9 }], [], [{ f := { a := 19, cp := 1, j := 0, c := 1, twoK := 4 }, P := 19, k := 11 }], [{ f := { a := 55, cp := 19, j := 0, c := 19, twoK := 4 }, P := 19, k := 12 }], [{ f := { a := 11, cp := 19, j := 0, c := 19, twoK := 4 }, P := 19, k := 13 }], [], [], [], [], [{ f := { a := 19, cp := 19, j := 0, c := 19, twoK := 4 }, P := 19, k := 18 }]],
    a13 := [true, false, true, true, true, true, true, true, false, false, true, true, false],
    a17 := [true, true, false, false, true, true, true, true, false, true, true, false, true, true, false, true, true],
    a19 := [true, false, true, true, true, true, true, true, true, false, true, false, false, false, true, true, true, true, false] }

set_option maxRecDepth 400000 in
def class11 : Class4 :=
  { s := 2041,
    f13 := [[{ f := { a := 15, cp := 13, j := 1, c := 26, twoK := 8 }, P := 13, k := 0 }], [{ f := { a := 55, cp := 13, j := 1, c := 26, twoK := 8 }, P := 13, k := 1 }], [], [], [], [{ f := { a := 15, cp := 13, j := 1, c := 26, twoK := 8 }, P := 13, k := 5 }], [], [{ f := { a := 39, cp := 1, j := 1, c := 2, twoK := 8 }, P := 13, k := 7 }], [{ f := { a := 455, cp := 3, j := 1, c := 6, twoK := 8 }, P := 13, k := 8 }], [], [], [{ f := { a := 39, cp := 5, j := 0, c := 5, twoK := 4 }, P := 13, k := 11 }], []],
    f17 := [[], [{ f := { a := 7, cp := 17, j := 1, c := 34, twoK := 8 }, P := 17, k := 1 }], [], [], [], [], [], [], [{ f := { a := 119, cp := 5, j := 2, c := 20, twoK := 8 }, P := 17, k := 8 }], [{ f := { a := 3, cp := 17, j := 0, c := 17, twoK := 4 }, P := 17, k := 9 }], [], [], [], [], [], [{ f := { a := 3, cp := 17, j := 0, c := 17, twoK := 4 }, P := 17, k := 15 }], []],
    f19 := [[], [{ f := { a := 95, cp := 3, j := 1, c := 6, twoK := 8 }, P := 19, k := 1 }], [], [], [], [{ f := { a := 19, cp := 19, j := 0, c := 19, twoK := 4 }, P := 19, k := 5 }], [], [{ f := { a := 7, cp := 19, j := 2, c := 76, twoK := 8 }, P := 19, k := 7 }], [{ f := { a := 19, cp := 5, j := 0, c := 5, twoK := 4 }, P := 19, k := 8 }], [], [], [], [], [], [], [], [], [{ f := { a := 19, cp := 1, j := 0, c := 1, twoK := 4 }, P := 19, k := 17 }], []],
    a13 := [false, false, true, true, true, false, true, false, false, true, true, false, true],
    a17 := [true, false, true, true, true, true, true, true, false, false, true, true, true, true, true, false, true],
    a19 := [true, false, true, true, true, false, true, false, false, true, true, true, true, true, true, true, true, false, true] }

set_option maxRecDepth 400000 in
def class12 : Class4 :=
  { s := 2209,
    f13 := [[], [], [{ f := { a := 7, cp := 13, j := 0, c := 13, twoK := 4 }, P := 13, k := 2 }], [], [{ f := { a := 39, cp := 13, j := 1, c := 26, twoK := 8 }, P := 13, k := 4 }], [], [], [], [], [], [], [{ f := { a := 39, cp := 1, j := 1, c := 2, twoK := 8 }, P := 13, k := 11 }], [{ f := { a := 11, cp := 39, j := 0, c := 39, twoK := 4 }, P := 13, k := 12 }]],
    f17 := [[], [], [{ f := { a := 3, cp := 17, j := 0, c := 17, twoK := 4 }, P := 17, k := 2 }], [], [], [{ f := { a := 7, cp := 17, j := 1, c := 34, twoK := 8 }, P := 17, k := 5 }], [], [{ f := { a := 255, cp := 11, j := 2, c := 44, twoK := 8 }, P := 17, k := 7 }], [], [{ f := { a := 255, cp := 7, j := 1, c := 14, twoK := 8 }, P := 17, k := 9 }], [], [], [], [{ f := { a := 3, cp := 17, j := 0, c := 17, twoK := 4 }, P := 17, k := 13 }], [{ f := { a := 11, cp := 17, j := 0, c := 17, twoK := 4 }, P := 17, k := 14 }], [], []],
    f19 := [[], [], [], [], [], [], [{ f := { a := 95, cp := 1, j := 2, c := 4, twoK := 8 }, P := 19, k := 6 }], [], [{ f := { a := 19, cp := 1, j := 0, c := 1, twoK := 4 }, P := 19, k := 8 }], [], [], [{ f := { a := 1463, cp := 3, j := 1, c := 6, twoK := 8 }, P := 19, k := 11 }], [], [], [], [{ f := { a := 19, cp := 19, j := 0, c := 19, twoK := 4 }, P := 19, k := 15 }], [], [{ f := { a := 7, cp := 19, j := 2, c := 76, twoK := 8 }, P := 19, k := 17 }], []],
    a13 := [true, true, false, true, false, true, true, true, true, true, true, false, false],
    a17 := [true, true, false, true, true, false, true, false, true, false, true, true, true, false, false, true, true],
    a19 := [true, true, true, true, true, true, false, true, false, true, true, false, true, true, true, false, true, false, true] }

set_option maxRecDepth 400000 in
def class13 : Class4 :=
  { s := 2521,
    f13 := [[], [], [{ f := { a := 39, cp := 5, j := 0, c := 5, twoK := 4 }, P := 13, k := 2 }], [], [{ f := { a := 15, cp := 13, j := 1, c := 26, twoK := 8 }, P := 13, k := 4 }], [], [], [], [], [{ f := { a := 15, cp := 13, j := 1, c := 26, twoK := 8 }, P := 13, k := 9 }], [], [{ f := { a := 39, cp := 1, j := 1, c := 2, twoK := 8 }, P := 13, k := 11 }], []],
    f17 := [[], [{ f := { a := 3, cp := 17, j := 0, c := 17, twoK := 4 }, P := 17, k := 1 }], [], [], [], [], [], [{ f := { a := 3, cp := 17, j := 0, c := 17, twoK := 4 }, P := 17, k := 7 }], [], [], [{ f := { a := 7, cp := 17, j := 2, c := 68, twoK := 8 }, P := 17, k := 10 }], [{ f := { a := 119, cp := 55, j := 1, c := 110, twoK := 8 }, P := 17, k := 11 }], [], [{ f := { a := 119, cp := 3, j := 2, c := 12, twoK := 8 }, P := 17, k := 13 }], [], [{ f := { a := 119, cp := 33, j := 0, c := 33, twoK := 4 }, P := 17, k := 15 }], []],
    f19 := [[], [{ f := { a := 19, cp := 19, j := 0, c := 19, twoK := 4 }, P := 19, k := 1 }], [], [{ f := { a := 7, cp := 19, j := 0, c := 19, twoK := 4 }, P := 19, k := 3 }], [{ f := { a := 19, cp := 5, j := 0, c := 5, twoK := 4 }, P := 19, k := 4 }], [], [], [], [], [], [], [], [], [{ f := { a := 19, cp := 1, j := 0, c := 1, twoK := 4 }, P := 19, k := 13 }], [], [], [{ f := { a := 95, cp := 3, j := 1, c := 6, twoK := 8 }, P := 19, k := 16 }], [], []],
    a13 := [true, true, false, true, false, true, true, true, true, false, true, false, true],
    a17 := [true, false, true, true, true, true, true, false, true, true, false, false, true, false, true, false, true],
    a19 := [true, false, true, false, false, true, true, true, true, true, true, true, true, false, true, true, false, true, true] }

set_option maxRecDepth 400000 in
def class14 : Class4 :=
  { s := 2641,
    f13 := [[], [], [], [{ f := { a := 39, cp := 5, j := 0, c := 5, twoK := 4 }, P := 13, k := 3 }], [], [{ f := { a := 15, cp := 13, j := 1, c := 26, twoK := 8 }, P := 13, k := 5 }], [], [], [], [], [{ f := { a := 15, cp := 13, j := 1, c := 26, twoK := 8 }, P := 13, k := 10 }], [], [{ f := { a := 39, cp := 1, j := 1, c := 2, twoK := 8 }, P := 13, k := 12 }]],
    f17 := [[], [], [], [], [], [{ f := { a := 3, cp := 17, j := 0, c := 17, twoK := 4 }, P := 17, k := 5 }], [], [], [{ f := { a := 7, cp := 17, j := 0, c := 17, twoK := 4 }, P := 17, k := 8 }], [], [{ f := { a := 119, cp := 5, j := 1, c := 10, twoK := 8 }, P := 17, k := 10 }], [], [], [], [], [{ f := { a := 119, cp := 3, j := 0, c := 3, twoK := 4 }, P := 17, k := 15 }], [{ f := { a := 3, cp := 17, j := 0, c := 17, twoK := 4 }, P := 17, k := 16 }]],
    f19 := [[{ f := { a := 19, cp := 19, j := 0, c := 19, twoK := 4 }, P := 19, k := 0 }], [], [{ f := { a := 7, cp := 19, j := 1, c := 38, twoK := 8 }, P := 19, k := 2 }], [{ f := { a := 19, cp := 5, j := 0, c := 5, twoK := 4 }, P := 19, k := 3 }], [], [], [], [], [{ f := { a := 19, cp := 7, j := 0, c := 7, twoK := 4 }, P := 19, k := 8 }], [], [], [], [{ f := { a := 19, cp := 1, j := 0, c := 1, twoK := 4 }, P := 19, k := 12 }], [], [{ f := { a := 11, cp := 19, j := 0, c := 19, twoK := 4 }, P := 19, k := 14 }], [{ f := { a := 95, cp := 3, j := 1, c := 6, twoK := 8 }, P := 19, k := 15 }], [], [], []],
    a13 := [true, true, true, false, true, false, true, true, true, true, false, true, false],
    a17 := [true, true, true, true, true, false, true, true, false, true, false, true, true, true, true, false, false],
    a19 := [false, true, false, false, true, true, true, true, false, true, true, true, false, true, false, false, true, true, true] }

set_option maxRecDepth 400000 in
def class15 : Class4 :=
  { s := 2689,
    f13 := [[], [{ f := { a := 39, cp := 11, j := 0, c := 11, twoK := 4 }, P := 13, k := 1 }], [{ f := { a := 39, cp := 1, j := 1, c := 2, twoK := 8 }, P := 13, k := 2 }], [], [], [], [{ f := { a := 7, cp := 13, j := 1, c := 26, twoK := 8 }, P := 13, k := 6 }], [], [{ f := { a := 39, cp := 13, j := 1, c := 26, twoK := 8 }, P := 13, k := 8 }], [], [], [], []],
    f17 := [[{ f := { a := 119, cp := 3, j := 2, c := 12, twoK := 8 }, P := 17, k := 0 }], [], [], [], [], [{ f := { a := 3, cp := 17, j := 0, c := 17, twoK := 4 }, P := 17, k := 5 }], [{ f := { a := 11, cp := 51, j := 0, c := 51, twoK := 4 }, P := 17, k := 6 }], [], [], [], [], [{ f := { a := 3, cp := 17, j := 0, c := 17, twoK := 4 }, P := 17, k := 11 }], [], [], [{ f := { a := 7, cp := 17, j := 2, c := 68, twoK := 8 }, P := 17, k := 14 }], [], []],
    f19 := [[], [], [{ f := { a := 95, cp := 1, j := 2, c := 4, twoK := 8 }, P := 19, k := 2 }], [], [{ f := { a := 19, cp := 1, j := 0, c := 1, twoK := 4 }, P := 19, k := 4 }], [], [{ f := { a := 11, cp := 95, j := 0, c := 95, twoK := 4 }, P := 19, k := 6 }], [], [], [], [], [{ f := { a := 19, cp := 19, j := 0, c := 19, twoK := 4 }, P := 19, k := 11 }], [], [{ f := { a := 7, cp := 19, j := 0, c := 19, twoK := 4 }, P := 19, k := 13 }], [], [], [], [], []],
    a13 := [true, false, false, true, true, true, false, true, false, true, true, true, true],
    a17 := [false, true, true, true, true, false, false, true, true, true, true, false, true, true, false, true, true],
    a19 := [true, true, false, true, false, true, false, true, true, true, true, false, true, false, true, true, true, true, true] }

set_option maxRecDepth 400000 in
def class16 : Class4 :=
  { s := 2809,
    f13 := [[], [], [], [{ f := { a := 39, cp := 1, j := 1, c := 2, twoK := 8 }, P := 13, k := 3 }], [{ f := { a := 11, cp := 65, j := 0, c := 65, twoK := 4 }, P := 13, k := 4 }], [], [], [{ f := { a := 7, cp := 13, j := 2, c := 52, twoK := 8 }, P := 13, k := 7 }], [], [{ f := { a := 39, cp := 13, j := 1, c := 26, twoK := 8 }, P := 13, k := 9 }], [], [], []],
    f17 := [[], [], [{ f := { a := 119, cp := 3, j := 0, c := 3, twoK := 4 }, P := 17, k := 2 }], [{ f := { a := 3, cp := 17, j := 0, c := 17, twoK := 4 }, P := 17, k := 3 }], [], [], [{ f := { a := 51, cp := 11, j := 0, c := 11, twoK := 4 }, P := 17, k := 6 }], [], [], [{ f := { a := 3, cp := 17, j := 0, c := 17, twoK := 4 }, P := 17, k := 9 }], [], [], [{ f := { a := 7, cp := 17, j := 0, c := 17, twoK := 4 }, P := 17, k := 12 }], [], [], [], []],
    f19 := [[], [{ f := { a := 95, cp := 1, j := 2, c := 4, twoK := 8 }, P := 19, k := 1 }], [], [{ f := { a := 19, cp := 1, j := 0, c := 1, twoK := 4 }, P := 19, k := 3 }], [], [{ f := { a := 11, cp := 285, j := 0, c := 285, twoK := 4 }, P := 19, k := 5 }], [{ f := { a := 95, cp := 11, j := 2, c := 44, twoK := 8 }, P := 19, k := 6 }], [], [], [], [{ f := { a := 19, cp := 19, j := 0, c := 19, twoK := 4 }, P := 19, k := 10 }], [], [{ f := { a := 7, cp := 19, j := 1, c := 38, twoK := 8 }, P := 19, k := 12 }], [], [], [], [], [], [{ f := { a := 19, cp := 7, j := 0, c := 7, twoK := 4 }, P := 19, k := 18 }]],
    a13 := [true, true, true, false, false, true, true, false, true, false, true, true, true],
    a17 := [true, true, false, false, true, true, false, true, true, false, true, true, false, true, true, true, true],
    a19 := [true, false, true, false, true, false, false, true, true, true, false, true, false, true, true, true, true, true, false] }

set_option maxRecDepth 400000 in
def class17 : Class4 :=
  { s := 3361,
    f13 := [[], [], [], [{ f := { a := 15, cp := 13, j := 1, c := 26, twoK := 8 }, P := 13, k := 3 }], [], [{ f := { a := 39, cp := 1, j := 1, c := 2, twoK := 8 }, P := 13, k := 5 }], [], [], [], [{ f := { a := 39, cp := 5, j := 0, c := 5, twoK := 4 }, P := 13, k := 9 }], [{ f := { a := 231, cp := 13, j := 1, c := 26, twoK := 8 }, P := 13, k := 10 }], [{ f := { a := 15, cp := 13, j := 1, c := 26, twoK := 8 }, P := 13, k := 11 }], [{ f := { a := 55, cp := 13, j := 1, c := 26, twoK := 8 }, P := 13, k := 12 }]],
    f17 := [[], [], [], [], [{ f := { a := 3, cp := 17, j := 0, c := 17, twoK := 4 }, P := 17, k := 4 }], [], [], [], [], [], [{ f := { a := 3, cp := 17, j := 0, c := 17, twoK := 4 }, P := 17, k := 10 }], [], [], [{ f := { a := 7, cp := 17, j := 2, c := 68, twoK := 8 }, P := 17, k := 13 }], [], [], [{ f := { a := 119, cp := 3, j := 2, c := 12, twoK := 8 }, P := 17, k := 16 }]],
    f19 := [[], [], [], [], [], [], [{ f := { a := 19, cp := 1, j := 0, c := 1, twoK := 4 }, P := 19, k := 6 }], [], [], [{ f := { a := 95, cp := 3, j := 1, c := 6, twoK := 8 }, P := 19, k := 9 }], [], [], [], [{ f := { a := 19, cp := 19, j := 0, c := 19, twoK := 4 }, P := 19, k := 13 }], [], [{ f := { a := 7, cp := 19, j := 0, c := 19, twoK := 4 }, P := 19, k := 15 }], [{ f := { a := 19, cp := 5, j := 0, c := 5, twoK := 4 }, P := 19, k := 16 }], [], []],
    a13 := [true, true, true, false, true, false, true, true, true, false, false, false, false],
    a17 := [true, true, true, true, false, true, true, true, true, true, false, true, true, false, true, true, false],
    a19 := [true, true, true, true, true, true, false, true, true, false, true, true, true, false, true, false, false, true, true] }

set_option maxRecDepth 400000 in
def class18 : Class4 :=
  { s := 3481,
    f13 := [[], [], [], [], [{ f := { a := 15, cp := 13, j := 1, c := 26, twoK := 8 }, P := 13, k := 4 }], [{ f := { a := 39, cp := 11, j := 0, c := 11, twoK := 4 }, P := 13, k := 5 }], [{ f := { a := 39, cp := 1, j := 1, c := 2, twoK := 8 }, P := 13, k := 6 }], [{ f := { a := 39, cp := 55, j := 1, c := 110, twoK := 8 }, P := 13, k := 7 }], [], [], [{ f := { a := 39, cp := 5, j := 0, c := 5, twoK := 4 }, P := 13, k := 10 }], [], [{ f := { a := 15, cp := 13, j := 1, c := 26, twoK := 8 }, P := 13, k := 12 }]],
    f17 := [[], [{ f := { a := 119, cp := 3, j := 0, c := 3, twoK := 4 }, P := 17, k := 1 }], [{ f := { a := 3, cp := 17, j := 0, c := 17, twoK := 4 }, P := 17, k := 2 }], [{ f := { a := 11, cp := 51, j := 0, c := 51, twoK := 4 }, P := 17, k := 3 }], [], [], [], [], [{ f := { a := 3, cp := 17, j := 0, c := 17, twoK := 4 }, P := 17, k := 8 }], [], [], [{ f := { a := 7, cp := 17, j := 0, c := 17, twoK := 4 }, P := 17, k := 11 }], [], [{ f := { a := 119, cp := 5, j := 1, c := 10, twoK := 8 }, P := 17, k := 13 }], [], [], []],
    f19 := [[], [{ f := { a := 19, cp := 7, j := 0, c := 7, twoK := 4 }, P := 19, k := 1 }], [], [], [], [{ f := { a := 19, cp := 1, j := 0, c := 1, twoK := 4 }, P := 19, k := 5 }], [], [], [{ f := { a := 95, cp := 3, j := 1, c := 6, twoK := 8 }, P := 19, k := 8 }], [], [], [], [{ f := { a := 19, cp := 19, j := 0, c := 19, twoK := 4 }, P := 19, k := 12 }], [], [{ f := { a := 7, cp := 19, j := 1, c := 38, twoK := 8 }, P := 19, k := 14 }], [{ f := { a := 19, cp := 5, j := 0, c := 5, twoK := 4 }, P := 19, k := 15 }], [], [], []],
    a13 := [true, true, true, true, false, false, false, false, true, true, false, true, false],
    a17 := [true, false, false, false, true, true, true, true, false, true, true, false, true, false, true, true, true],
    a19 := [true, false, true, true, true, false, true, true, false, true, true, true, false, true, false, false, true, true, true] }

set_option maxRecDepth 400000 in
def class19 : Class4 :=
  { s := 3529,
    f13 := [[{ f := { a := 7, cp := 13, j := 1, c := 26, twoK := 8 }, P := 13, k := 0 }], [], [{ f := { a := 39, cp := 13, j := 1, c := 26, twoK := 8 }, P := 13, k := 2 }], [], [], [], [], [], [], [{ f := { a := 39, cp := 1, j := 1, c := 2, twoK := 8 }, P := 13, k := 9 }], [{ f := { a := 11, cp := 39, j := 0, c := 39, twoK := 4 }, P := 13, k := 10 }], [], []],
    f17 := [[{ f := { a := 7, cp := 17, j := 2, c := 68, twoK := 8 }, P := 17, k := 0 }], [], [{ f := { a := 255, cp := 11, j := 2, c := 44, twoK := 8 }, P := 17, k := 2 }], [{ f := { a := 119, cp := 3, j := 2, c := 12, twoK := 8 }, P := 17, k := 3 }], [], [], [], [], [{ f := { a := 3, cp := 17, j := 0, c := 17, twoK := 4 }, P := 17, k := 8 }], [{ f := { a := 11, cp := 17, j := 0, c := 17, twoK := 4 }, P := 17, k := 9 }], [], [], [], [], [{ f := { a := 3, cp := 17, j := 0, c := 17, twoK := 4 }, P := 17, k := 14 }], [], []],
    f19 := [[], [], [], [], [{ f := { a := 19, cp := 19, j := 0, c := 19, twoK := 4 }, P := 19, k := 4 }], [], [{ f := { a := 7, cp := 19, j := 0, c := 19, twoK := 4 }, P := 19, k := 6 }], [], [], [], [], [], [], [], [{ f := { a := 95, cp := 1, j := 2, c := 4, twoK := 8 }, P := 19, k := 14 }], [], [{ f := { a := 19, cp := 1, j := 0, c := 1, twoK := 4 }, P := 19, k := 16 }], [], []],
    a13 := [false, true, false, true, true, true, true, true, true, false, false, true, true],
    a17 := [false, true, false, false, true, true, true, true, false, false, true, true, true, true, false, true, true],
    a19 := [true, true, true, true, false, true, false, true, true, true, true, true, true, true, false, true, false, true, true] }

set_option maxRecDepth 400000 in
def class20 : Class4 :=
  { s := 3721,
    f13 := [[], [{ f := { a := 15, cp := 13, j := 1, c := 26, twoK := 8 }, P := 13, k := 1 }], [], [], [], [], [{ f := { a := 15, cp := 13, j := 1, c := 26, twoK := 8 }, P := 13, k := 6 }], [{ f := { a := 195, cp := 11, j := 0, c := 11, twoK := 4 }, P := 13, k := 7 }], [{ f := { a := 39, cp := 1, j := 1, c := 2, twoK := 8 }, P := 13, k := 8 }], [{ f := { a := 455, cp := 3, j := 1, c := 6, twoK := 8 }, P := 13, k := 9 }], [], [], [{ f := { a := 39, cp := 5, j := 0, c := 5, twoK := 4 }, P := 13, k := 12 }]],
    f17 := [[], [], [], [], [{ f := { a := 3, cp := 17, j := 0, c := 17, twoK := 4 }, P := 17, k := 4 }], [], [], [{ f := { a := 7, cp := 17, j := 1, c := 34, twoK := 8 }, P := 17, k := 7 }], [], [], [], [], [], [], [{ f := { a := 119, cp := 5, j := 2, c := 20, twoK := 8 }, P := 17, k := 14 }], [{ f := { a := 3, cp := 17, j := 0, c := 17, twoK := 4 }, P := 17, k := 15 }], []],
    f19 := [[], [], [], [{ f := { a := 19, cp := 1, j := 0, c := 1, twoK := 4 }, P := 19, k := 3 }], [], [{ f := { a := 11, cp := 57, j := 0, c := 57, twoK := 4 }, P := 19, k := 5 }], [{ f := { a := 95, cp := 3, j := 1, c := 6, twoK := 8 }, P := 19, k := 6 }], [], [], [{ f := { a := 19, cp := 11, j := 0, c := 11, twoK := 4 }, P := 19, k := 9 }], [{ f := { a := 19, cp := 19, j := 0, c := 19, twoK := 4 }, P := 19, k := 10 }], [], [{ f := { a := 7, cp := 19, j := 2, c := 76, twoK := 8 }, P := 19, k := 12 }], [{ f := { a := 19, cp := 5, j := 0, c := 5, twoK := 4 }, P := 19, k := 13 }], [], [], [], [], []],
    a13 := [true, false, true, true, true, true, false, false, false, false, true, true, false],
    a17 := [true, true, true, true, false, true, true, false, true, true, true, true, true, true, false, false, true],
    a19 := [true, true, true, false, true, false, false, true, true, false, false, true, false, false, true, true, true, true, true] }

set_option maxRecDepth 400000 in
def class21 : Class4 :=
  { s := 4321,
    f13 := [[{ f := { a := 39, cp := 1, j := 1, c := 2, twoK := 8 }, P := 13, k := 0 }], [{ f := { a := 11, cp := 39, j := 0, c := 39, twoK := 4 }, P := 13, k := 1 }], [], [], [{ f := { a := 39, cp := 5, j := 0, c := 5, twoK := 4 }, P := 13, k := 4 }], [], [{ f := { a := 15, cp := 13, j := 1, c := 26, twoK := 8 }, P := 13, k := 6 }], [], [], [], [], [{ f := { a := 15, cp := 13, j := 1, c := 26, twoK := 8 }, P := 13, k := 11 }], []],
    f17 := [[], [], [], [], [{ f := { a := 119, cp := 3, j := 0, c := 3, twoK := 4 }, P := 17, k := 4 }], [{ f := { a := 3, cp := 17, j := 0, c := 17, twoK := 4 }, P := 17, k := 5 }], [{ f := { a := 11, cp := 17, j := 0, c := 17, twoK := 4 }, P := 17, k := 6 }], [], [{ f := { a := 255, cp := 11, j := 0, c := 11, twoK := 4 }, P := 17, k := 8 }], [], [], [{ f := { a := 3, cp := 17, j := 0, c := 17, twoK := 4 }, P := 17, k := 11 }], [], [], [{ f := { a := 7, cp := 17, j := 0, c := 17, twoK := 4 }, P := 17, k := 14 }], [], [{ f := { a := 119, cp := 5, j := 1, c := 10, twoK := 8 }, P := 17, k := 16 }]],
    f19 := [[], [{ f := { a := 95, cp := 3, j := 1, c := 6, twoK := 8 }, P := 19, k := 1 }], [], [], [], [{ f := { a := 19, cp := 19, j := 0, c := 19, twoK := 4 }, P := 19, k := 5 }], [], [{ f := { a := 7, cp := 19, j := 1, c := 38, twoK := 8 }, P := 19, k := 7 }], [{ f := { a := 19, cp := 5, j := 0, c := 5, twoK := 4 }, P := 19, k := 8 }], [], [], [], [], [{ f := { a := 19, cp := 7, j := 0, c := 7, twoK := 4 }, P := 19, k := 13 }], [], [], [], [{ f := { a := 19, cp := 1, j := 0, c := 1, twoK := 4 }, P := 19, k := 17 }], []],
    a13 := [false, false, true, true, false, true, false, true, true, true, true, false, true],
    a17 := [true, true, true, true, false, false, false, true, false, true, true, false, true, true, false, true, false],
    a19 := [true, false, true, true, true, false, true, false, false, true, true, true, true, false, true, true, true, false, true] }

set_option maxRecDepth 400000 in
def class22 : Class4 :=
  { s := 4489,
    f13 := [[], [], [], [], [{ f := { a := 39, cp := 1, j := 1, c := 2, twoK := 8 }, P := 13, k := 4 }], [{ f := { a := 11, cp := 195, j := 0, c := 195, twoK := 4 }, P := 13, k := 5 }], [], [], [{ f := { a := 7, cp := 13, j := 2, c := 52, twoK := 8 }, P := 13, k := 8 }], [], [{ f := { a := 39, cp := 13, j := 1, c := 26, twoK := 8 }, P := 13, k := 10 }], [], []],
    f17 := [[], [{ f := { a := 7, cp := 17, j := 0, c := 17, twoK := 4 }, P := 17, k := 1 }], [], [], [], [], [], [], [{ f := { a := 119, cp := 3, j := 0, c := 3, twoK := 4 }, P := 17, k := 8 }], [{ f := { a := 3, cp := 17, j := 0, c := 17, twoK := 4 }, P := 17, k := 9 }], [{ f := { a := 11, cp := 85, j := 0, c := 85, twoK := 4 }, P := 17, k := 10 }], [], [], [], [], [{ f := { a := 3, cp := 17, j := 0, c := 17, twoK := 4 }, P := 17, k := 15 }], []],
    f19 := [[], [], [], [], [{ f := { a := 19, cp := 7, j := 0, c := 7, twoK := 4 }, P := 19, k := 4 }], [], [{ f := { a := 95, cp := 1, j := 2, c := 4, twoK := 8 }, P := 19, k := 6 }], [], [{ f := { a := 19, cp := 1, j := 0, c := 1, twoK := 4 }, P := 19, k := 8 }], [{ f := { a := 55, cp := 19, j := 0, c := 19, twoK := 4 }, P := 19, k := 9 }], [{ f := { a := 11, cp := 19, j := 0, c := 19, twoK := 4 }, P := 19, k := 10 }], [], [], [], [], [{ f := { a := 19, cp := 19, j := 0, c := 19, twoK := 4 }, P := 19, k := 15 }], [], [{ f := { a := 7, cp := 19, j := 1, c := 38, twoK := 8 }, P := 19, k := 17 }], []],
    a13 := [true, true, true, true, false, false, true, true, false, true, false, true, true],
    a17 := [true, false, true, true, true, true, true, true, false, false, false, true, true, true, true, false, true],
    a19 := [true, true, true, true, false, true, false, true, false, false, false, true, true, true, true, false, true, false, true] }

set_option maxRecDepth 400000 in
def class23 : Class4 :=
  { s := 5041,
    f13 := [[], [], [], [], [{ f := { a := 15, cp := 13, j := 1, c := 26, twoK := 8 }, P := 13, k := 4 }], [{ f := { a := 195, cp := 11, j := 0, c := 11, twoK := 4 }, P := 13, k := 5 }], [{ f := { a := 39, cp := 1, j := 1, c := 2, twoK := 8 }, P := 13, k := 6 }], [{ f := { a := 11, cp := 13, j := 0, c := 13, twoK := 4 }, P := 13, k := 7 }], [], [], [{ f := { a := 39, cp := 5, j := 0, c := 5, twoK := 4 }, P := 13, k := 10 }], [], [{ f := { a := 15, cp := 13, j := 1, c := 26, twoK := 8 }, P := 13, k := 12 }]],
    f17 := [[], [], [{ f := { a := 7, cp := 17, j := 2, c := 68, twoK := 8 }, P := 17, k := 2 }], [], [], [{ f := { a := 119, cp := 3, j := 2, c := 12, twoK := 8 }, P := 17, k := 5 }], [], [], [], [], [{ f := { a := 3, cp := 17, j := 0, c := 17, twoK := 4 }, P := 17, k := 10 }], [], [], [{ f := { a := 231, cp := 17, j := 2, c := 68, twoK := 8 }, P := 17, k := 13 }], [], [], [{ f := { a := 3, cp := 17, j := 0, c := 17, twoK := 4 }, P := 17, k := 16 }]],
    f19 := [[], [{ f := { a := 7, cp := 19, j := 0, c := 19, twoK := 4 }, P := 19, k := 1 }], [{ f := { a := 19, cp := 5, j := 0, c := 5, twoK := 4 }, P := 19, k := 2 }], [], [], [], [], [], [], [], [], [{ f := { a := 19, cp := 1, j := 0, c := 1, twoK := 4 }, P := 19, k := 11 }], [{ f := { a := 55, cp := 133, j := 1, c := 266, twoK := 8 }, P := 19, k := 12 }], [{ f := { a := 11, cp := 57, j := 0, c := 57, twoK := 4 }, P := 19, k := 13 }], [{ f := { a := 95, cp := 3, j := 1, c := 6, twoK := 8 }, P := 19, k := 14 }], [], [], [{ f := { a := 19, cp := 11, j := 0, c := 11, twoK := 4 }, P := 19, k := 17 }], [{ f := { a := 19, cp := 19, j := 0, c := 19, twoK := 4 }, P := 19, k := 18 }]],
    a13 := [true, true, true, true, false, false, false, false, true, true, false, true, false],
    a17 := [true, true, false, true, true, false, true, true, true, true, false, true, true, false, true, true, false],
    a19 := [true, false, false, true, true, true, true, true, true, true, true, false, false, false, false, true, true, false, false] }

set_option maxRecDepth 400000 in
def class24 : Class4 :=
  { s := 5161,
    f13 := [[{ f := { a := 15, cp := 13, j := 1, c := 26, twoK := 8 }, P := 13, k := 0 }], [], [], [], [], [{ f := { a := 15, cp := 13, j := 1, c := 26, twoK := 8 }, P := 13, k := 5 }], [], [{ f := { a := 39, cp := 1, j := 1, c := 2, twoK := 8 }, P := 13, k := 7 }], [], [], [], [{ f := { a := 39, cp := 5, j := 0, c := 5, twoK := 4 }, P := 13, k := 11 }], []],
    f17 := [[{ f := { a := 7, cp := 17, j := 0, c := 17, twoK := 4 }, P := 17, k := 0 }], [], [{ f := { a := 119, cp := 5, j := 1, c := 10, twoK := 8 }, P := 17, k := 2 }], [], [], [{ f := { a := 119, cp := 55, j := 2, c := 220, twoK := 8 }, P := 17, k := 5 }], [], [{ f := { a := 119, cp := 3, j := 0, c := 3, twoK := 4 }, P := 17, k := 7 }], [{ f := { a := 3, cp := 17, j := 0, c := 17, twoK := 4 }, P := 17, k := 8 }], [], [], [], [], [{ f := { a := 119, cp := 33, j := 1, c := 66, twoK := 8 }, P := 17, k := 13 }], [{ f := { a := 3, cp := 17, j := 0, c := 17, twoK := 4 }, P := 17, k := 14 }], [], []],
    f19 := [[{ f := { a := 7, cp := 19, j := 1, c := 38, twoK := 8 }, P := 19, k := 0 }], [{ f := { a := 19, cp := 5, j := 0, c := 5, twoK := 4 }, P := 19, k := 1 }], [], [], [], [], [{ f := { a := 19, cp := 7, j := 0, c := 7, twoK := 4 }, P := 19, k := 6 }], [{ f := { a := 231, cp := 19, j := 1, c := 38, twoK := 8 }, P := 19, k := 7 }], [], [], [{ f := { a := 19, cp := 1, j := 0, c := 1, twoK := 4 }, P := 19, k := 10 }], [], [], [{ f := { a := 95, cp := 3, j := 1, c := 6, twoK := 8 }, P := 19, k := 13 }], [], [], [], [{ f := { a := 19, cp := 19, j := 0, c := 19, twoK := 4 }, P := 19, k := 17 }], []],
    a13 := [false, true, true, true, true, false, true, false, true, true, true, false, true],
    a17 := [false, true, false, true, true, false, true, false, false, true, true, true, true, false, false, true, true],
    a19 := [false, false, true, true, true, true, false, false, true, true, false, true, true, false, true, true, true, false, true] }

set_option maxRecDepth 400000 in
def class25 : Class4 :=
  { s := 5329,
    f13 := [[], [], [{ f := { a := 7, cp := 13, j := 2, c := 52, twoK := 8 }, P := 13, k := 2 }], [], [{ f := { a := 39, cp := 13, j := 1, c := 26, twoK := 8 }, P := 13, k := 4 }], [], [], [], [], [], [{ f := { a := 39, cp := 11, j := 0, c := 11, twoK := 4 }, P := 13, k := 10 }], [{ f := { a := 39, cp := 1, j := 1, c := 2, twoK := 8 }, P := 13, k := 11 }], []],
    f17 := [[], [{ f := { a := 3, cp := 17, j := 0, c := 17, twoK := 4 }, P := 17, k := 1 }], [], [], [{ f := { a := 7, cp := 17, j := 0, c := 17, twoK := 4 }, P := 17, k := 4 }], [], [], [], [], [], [], [{ f := { a := 119, cp := 3, j := 0, c := 3, twoK := 4 }, P := 17, k := 11 }], [{ f := { a := 3, cp := 17, j := 0, c := 17, twoK := 4 }, P := 17, k := 12 }], [{ f := { a := 11, cp := 51, j := 0, c := 51, twoK := 4 }, P := 17, k := 13 }], [], [], []],
    f19 := [[], [{ f := { a := 19, cp := 1, j := 0, c := 1, twoK := 4 }, P := 19, k := 1 }], [], [{ f := { a := 11, cp := 95, j := 0, c := 95, twoK := 4 }, P := 19, k := 3 }], [], [], [], [], [{ f := { a := 19, cp := 19, j := 0, c := 19, twoK := 4 }, P := 19, k := 8 }], [], [{ f := { a := 7, cp := 19, j := 1, c := 38, twoK := 8 }, P := 19, k := 10 }], [], [], [], [], [], [{ f := { a := 19, cp := 7, j := 0, c := 7, twoK := 4 }, P := 19, k := 16 }], [], [{ f := { a := 95, cp := 1, j := 2, c := 4, twoK := 8 }, P := 19, k := 18 }]],
    a13 := [true, true, false, true, false, true, true, true, true, true, false, false, true],
    a17 := [true, false, true, true, false, true, true, true, true, true, true, false, false, false, true, true, true],
    a19 := [true, false, true, false, true, true, true, true, false, true, false, true, true, true, true, true, false, true, false] }

set_option maxRecDepth 400000 in
def class26 : Class4 :=
  { s := 5569,
    f13 := [[{ f := { a := 39, cp := 1, j := 1, c := 2, twoK := 8 }, P := 13, k := 0 }], [{ f := { a := 11, cp := 13, j := 0, c := 13, twoK := 4 }, P := 13, k := 1 }], [], [], [{ f := { a := 7, cp := 13, j := 0, c := 13, twoK := 4 }, P := 13, k := 4 }], [], [{ f := { a := 39, cp := 13, j := 1, c := 26, twoK := 8 }, P := 13, k := 6 }], [], [], [], [], [], []],
    f17 := [[{ f := { a := 7, cp := 17, j := 1, c := 34, twoK := 8 }, P := 17, k := 0 }], [], [], [], [{ f := { a := 255, cp := 7, j := 1, c := 14, twoK := 8 }, P := 17, k := 4 }], [], [], [], [{ f := { a := 3, cp := 17, j := 0, c := 17, twoK := 4 }, P := 17, k := 8 }], [{ f := { a := 11, cp := 255, j := 0, c := 255, twoK := 4 }, P := 17, k := 9 }], [], [], [], [], [{ f := { a := 3, cp := 17, j := 0, c := 17, twoK := 4 }, P := 17, k := 14 }], [], []],
    f19 := [[], [{ f := { a := 11, cp := 57, j := 0, c := 57, twoK := 4 }, P := 19, k := 1 }], [], [], [], [{ f := { a := 19, cp := 11, j := 0, c := 11, twoK := 4 }, P := 19, k := 5 }], [{ f := { a := 19, cp := 19, j := 0, c := 19, twoK := 4 }, P := 19, k := 6 }], [], [{ f := { a := 7, cp := 19, j := 2, c := 76, twoK := 8 }, P := 19, k := 8 }], [], [], [], [], [], [], [], [{ f := { a := 95, cp := 1, j := 2, c := 4, twoK := 8 }, P := 19, k := 16 }], [], [{ f := { a := 19, cp := 1, j := 0, c := 1, twoK := 4 }, P := 19, k := 18 }]],
    a13 := [false, false, true, true, false, true, false, true, true, true, true, true, true],
    a17 := [false, true, true, true, false, true, true, true, false, false, true, true, true, true, false, true, true],
    a19 := [true, false, true, true, true, false, false, true, false, true, true, true, true, true, true, true, false, true, false] }

set_option maxRecDepth 400000 in
def class27 : Class4 :=
  { s := 6001,
    f13 := [[], [{ f := { a := 39, cp := 1, j := 1, c := 2, twoK := 8 }, P := 13, k := 1 }], [], [], [], [{ f := { a := 39, cp := 5, j := 0, c := 5, twoK := 4 }, P := 13, k := 5 }], [], [{ f := { a := 15, cp := 13, j := 1, c := 26, twoK := 8 }, P := 13, k := 7 }], [{ f := { a := 55, cp := 13, j := 1, c := 26, twoK := 8 }, P := 13, k := 8 }], [], [], [], [{ f := { a := 15, cp := 13, j := 1, c := 26, twoK := 8 }, P := 13, k := 12 }]],
    f17 := [[{ f := { a := 3, cp := 17, j := 0, c := 17, twoK := 4 }, P := 17, k := 0 }], [], [], [{ f := { a := 7, cp := 17, j := 0, c := 17, twoK := 4 }, P := 17, k := 3 }], [], [{ f := { a := 119, cp := 5, j := 1, c := 10, twoK := 8 }, P := 17, k := 5 }], [], [], [], [], [{ f := { a := 119, cp := 3, j := 0, c := 3, twoK := 4 }, P := 17, k := 10 }], [{ f := { a := 3, cp := 17, j := 0, c := 17, twoK := 4 }, P := 17, k := 11 }], [], [], [], [], []],
    f19 := [[], [], [], [{ f := { a := 19, cp := 1, j := 0, c := 1, twoK := 4 }, P := 19, k := 3 }], [], [], [{ f := { a := 95, cp := 3, j := 1, c := 6, twoK := 8 }, P := 19, k := 6 }], [], [], [], [{ f := { a := 19, cp := 19, j := 0, c := 19, twoK := 4 }, P := 19, k := 10 }], [], [{ f := { a := 7, cp := 19, j := 1, c := 38, twoK := 8 }, P := 19, k := 12 }], [{ f := { a := 19, cp := 5, j := 0, c := 5, twoK := 4 }, P := 19, k := 13 }], [], [], [], [], [{ f := { a := 19, cp := 7, j := 0, c := 7, twoK := 4 }, P := 19, k := 18 }]],
    a13 := [true, false, true, true, true, false, true, false, false, true, true, true, false],
    a17 := [false, true, true, false, true, false, true, true, true, true, false, false, true, true, true, true, true],
    a19 := [true, true, true, false, true, true, false, true, true, true, false, true, false, false, true, true, true, true, false] }

set_option maxRecDepth 400000 in
def class28 : Class4 :=
  { s := 6169,
    f13 := [[], [], [], [], [], [{ f := { a := 39, cp := 1, j := 1, c := 2, twoK := 8 }, P := 13, k := 5 }], [{ f := { a := 11, cp := 39, j := 0, c := 39, twoK := 4 }, P := 13, k := 6 }], [], [], [{ f := { a := 7, cp := 13, j := 2, c := 52, twoK := 8 }, P := 13, k := 9 }], [], [{ f := { a := 39, cp := 13, j := 1, c := 26, twoK := 8 }, P := 13, k := 11 }], []],
    f17 := [[], [{ f := { a := 231, cp := 17, j := 0, c := 17, twoK := 4 }, P := 17, k := 1 }], [], [], [{ f := { a := 3, cp := 17, j := 0, c := 17, twoK := 4 }, P := 17, k := 4 }], [], [], [{ f := { a := 7, cp := 17, j := 0, c := 17, twoK := 4 }, P := 17, k := 7 }], [], [{ f := { a := 255, cp := 11, j := 2, c := 44, twoK := 8 }, P := 17, k := 9 }], [], [], [], [], [{ f := { a := 119, cp := 3, j := 0, c := 3, twoK := 4 }, P := 17, k := 14 }], [{ f := { a := 3, cp := 17, j := 0, c := 17, twoK := 4 }, P := 17, k := 15 }], [{ f := { a := 11, cp := 17, j := 0, c := 17, twoK := 4 }, P := 17, k := 16 }]],
    f19 := [[], [{ f := { a := 19, cp := 19, j := 0, c := 19, twoK := 4 }, P := 19, k := 1 }], [], [{ f := { a := 7, cp := 19, j := 1, c := 38, twoK := 8 }, P := 19, k := 3 }], [], [], [], [], [], [{ f := { a := 19, cp := 7, j := 0, c := 7, twoK := 4 }, P := 19, k := 9 }], [], [{ f := { a := 95, cp := 1, j := 2, c := 4, twoK := 8 }, P := 19, k := 11 }], [], [{ f := { a := 19, cp := 1, j := 0, c := 1, twoK := 4 }, P := 19, k := 13 }], [], [], [], [], []],
    a13 := [true, true, true, true, true, false, false, true, true, false, true, false, true],
    a17 := [true, false, true, true, false, true, true, false, true, false, true, true, true, true, false, false, false],
    a19 := [true, false, true, false, true, true, true, true, true, false, true, false, true, false, true, true, true, true, true] }

set_option maxRecDepth 400000 in
def class29 : Class4 :=
  { s := 6241,
    f13 := [[], [{ f := { a := 15, cp := 13, j := 1, c := 26, twoK := 8 }, P := 13, k := 1 }], [], [{ f := { a := 39, cp := 1, j := 1, c := 2, twoK := 8 }, P := 13, k := 3 }], [{ f := { a := 455, cp := 3, j := 1, c := 6, twoK := 8 }, P := 13, k := 4 }], [], [], [{ f := { a := 39, cp := 5, j := 0, c := 5, twoK := 4 }, P := 13, k := 7 }], [], [{ f := { a := 15, cp := 13, j := 1, c := 26, twoK := 8 }, P := 13, k := 9 }], [], [{ f := { a := 143, cp := 21, j := 0, c := 21, twoK := 4 }, P := 13, k := 11 }], []],
    f17 := [[], [], [], [], [], [], [{ f := { a := 119, cp := 5, j := 2, c := 20, twoK := 8 }, P := 17, k := 6 }], [{ f := { a := 3, cp := 17, j := 0, c := 17, twoK := 4 }, P := 17, k := 7 }], [], [], [{ f := { a := 51, cp := 11, j := 0, c := 11, twoK := 4 }, P := 17, k := 10 }], [], [], [{ f := { a := 3, cp := 17, j := 0, c := 17, twoK := 4 }, P := 17, k := 13 }], [], [], [{ f := { a := 7, cp := 17, j := 1, c := 34, twoK := 8 }, P := 17, k := 16 }]],
    f19 := [[], [{ f := { a := 19, cp := 1, j := 0, c := 1, twoK := 4 }, P := 19, k := 1 }], [{ f := { a := 55, cp := 19, j := 2, c := 76, twoK := 8 }, P := 19, k := 2 }], [], [{ f := { a := 95, cp := 3, j := 1, c := 6, twoK := 8 }, P := 19, k := 4 }], [], [], [{ f := { a := 95, cp := 11, j := 0, c := 11, twoK := 4 }, P := 19, k := 7 }], [{ f := { a := 19, cp := 19, j := 0, c := 19, twoK := 4 }, P := 19, k := 8 }], [], [{ f := { a := 7, cp := 19, j := 2, c := 76, twoK := 8 }, P := 19, k := 10 }], [{ f := { a := 19, cp := 5, j := 0, c := 5, twoK := 4 }, P := 19, k := 11 }], [], [], [], [], [], [], []],
    a13 := [true, false, true, false, false, true, true, false, true, false, true, false, true],
    a17 := [true, true, true, true, true, true, false, false, true, true, false, true, true, false, true, true, false],
    a19 := [true, false, false, true, false, true, true, false, false, true, false, false, true, true, true, true, true, true, true] }

set_option maxRecDepth 400000 in
def class30 : Class4 :=
  { s := 6889,
    f13 := [[], [], [{ f := { a := 7, cp := 13, j := 1, c := 26, twoK := 8 }, P := 13, k := 2 }], [], [{ f := { a := 39, cp := 13, j := 1, c := 26, twoK := 8 }, P := 13, k := 4 }], [], [], [], [], [], [], [{ f := { a := 39, cp := 1, j := 1, c := 2, twoK := 8 }, P := 13, k := 11 }], [{ f := { a := 11, cp := 13, j := 0, c := 13, twoK := 4 }, P := 13, k := 12 }]],
    f17 := [[], [], [], [{ f := { a := 3, cp := 17, j := 0, c := 17, twoK := 4 }, P := 17, k := 3 }], [{ f := { a := 11, cp := 255, j := 0, c := 255, twoK := 4 }, P := 17, k := 4 }], [], [{ f := { a := 231, cp := 17, j := 2, c := 68, twoK := 8 }, P := 17, k := 6 }], [], [], [{ f := { a := 3, cp := 17, j := 0, c := 17, twoK := 4 }, P := 17, k := 9 }], [], [], [{ f := { a := 7, cp := 17, j := 2, c := 68, twoK := 8 }, P := 17, k := 12 }], [], [], [{ f := { a := 119, cp := 3, j := 2, c := 12, twoK := 8 }, P := 17, k := 15 }], []],
    f19 := [[], [], [], [], [], [{ f := { a := 95, cp := 1, j := 2, c := 4, twoK := 8 }, P := 19, k := 5 }], [], [{ f := { a := 19, cp := 1, j := 0, c := 1, twoK := 4 }, P := 19, k := 7 }], [], [{ f := { a := 11, cp := 57, j := 0, c := 57, twoK := 4 }, P := 19, k := 9 }], [], [], [], [{ f := { a := 19, cp := 11, j := 0, c := 11, twoK := 4 }, P := 19, k := 13 }], [{ f := { a := 19, cp := 19, j := 0, c := 19, twoK := 4 }, P := 19, k := 14 }], [], [{ f := { a := 7, cp := 19, j := 0, c := 19, twoK := 4 }, P := 19, k := 16 }], [], []],
    a13 := [true, true, false, true, false, true, true, true, true, true, true, false, false],
    a17 := [true, true, true, false, false, true, false, true, true, false, true, true, false, true, true, false, true],
    a19 := [true, true, true, true, true, false, true, false, true, false, true, true, true, false, false, true, false, true, true] }

set_option maxRecDepth 400000 in
def class31 : Class4 :=
  { s := 7561,
    f13 := [[], [{ f := { a := 39, cp := 1, j := 1, c := 2, twoK := 8 }, P := 13, k := 1 }], [], [], [], [{ f := { a := 39, cp := 5, j := 0, c := 5, twoK := 4 }, P := 13, k := 5 }], [], [{ f := { a := 15, cp := 13, j := 1, c := 26, twoK := 8 }, P := 13, k := 7 }], [], [], [], [], [{ f := { a := 15, cp := 13, j := 1, c := 26, twoK := 8 }, P := 13, k := 12 }]],
    f17 := [[], [], [{ f := { a := 3, cp := 17, j := 0, c := 17, twoK := 4 }, P := 17, k := 2 }], [], [], [{ f := { a := 51, cp := 11, j := 0, c := 11, twoK := 4 }, P := 17, k := 5 }], [], [], [{ f := { a := 3, cp := 17, j := 0, c := 17, twoK := 4 }, P := 17, k := 8 }], [], [], [{ f := { a := 7, cp := 17, j := 2, c := 68, twoK := 8 }, P := 17, k := 11 }], [], [], [{ f := { a := 119, cp := 3, j := 2, c := 12, twoK := 8 }, P := 17, k := 14 }], [], []],
    f19 := [[{ f := { a := 19, cp := 5, j := 0, c := 5, twoK := 4 }, P := 19, k := 0 }], [], [], [], [], [], [], [], [], [{ f := { a := 19, cp := 1, j := 0, c := 1, twoK := 4 }, P := 19, k := 9 }], [{ f := { a := 55, cp := 19, j := 2, c := 76, twoK := 8 }, P := 19, k := 10 }], [], [{ f := { a := 95, cp := 3, j := 1, c := 6, twoK := 8 }, P := 19, k := 12 }], [], [], [{ f := { a := 95, cp := 11, j := 0, c := 11, twoK := 4 }, P := 19, k := 15 }], [{ f := { a := 19, cp := 19, j := 0, c := 19, twoK := 4 }, P := 19, k := 16 }], [], [{ f := { a := 7, cp := 19, j := 0, c := 19, twoK := 4 }, P := 19, k := 18 }]],
    a13 := [true, false, true, true, true, false, true, false, true, true, true, true, false],
    a17 := [true, true, false, true, true, false, true, true, false, true, true, false, true, true, false, true, true],
    a19 := [false, true, true, true, true, true, true, true, true, false, false, true, false, true, true, false, false, true, false] }

set_option maxRecDepth 400000 in
def class32 : Class4 :=
  { s := 7681,
    f13 := [[{ f := { a := 15, cp := 13, j := 1, c := 26, twoK := 8 }, P := 13, k := 0 }], [{ f := { a := 195, cp := 11, j := 0, c := 11, twoK := 4 }, P := 13, k := 1 }], [{ f := { a := 39, cp := 1, j := 1, c := 2, twoK := 8 }, P := 13, k := 2 }], [{ f := { a := 11, cp := 13, j := 0, c := 13, twoK := 4 }, P := 13, k := 3 }], [], [], [{ f := { a := 39, cp := 5, j := 0, c := 5, twoK := 4 }, P := 13, k := 6 }], [], [{ f := { a := 15, cp := 13, j := 1, c := 26, twoK := 8 }, P := 13, k := 8 }], [], [], [], []],
    f17 := [[{ f := { a := 3, cp := 17, j := 0, c := 17, twoK := 4 }, P := 17, k := 0 }], [], [], [], [], [], [{ f := { a := 3, cp := 17, j := 0, c := 17, twoK := 4 }, P := 17, k := 6 }], [], [], [{ f := { a := 7, cp := 17, j := 0, c := 17, twoK := 4 }, P := 17, k := 9 }], [], [{ f := { a := 119, cp := 5, j := 1, c := 10, twoK := 8 }, P := 17, k := 11 }], [], [], [], [], [{ f := { a := 119, cp := 3, j := 0, c := 3, twoK := 4 }, P := 17, k := 16 }]],
    f19 := [[], [], [], [], [{ f := { a := 19, cp := 7, j := 0, c := 7, twoK := 4 }, P := 19, k := 4 }], [], [], [], [{ f := { a := 19, cp := 1, j := 0, c := 1, twoK := 4 }, P := 19, k := 8 }], [], [{ f := { a := 11, cp := 57, j := 0, c := 57, twoK := 4 }, P := 19, k := 10 }], [{ f := { a := 95, cp := 3, j := 1, c := 6, twoK := 8 }, P := 19, k := 11 }], [], [], [{ f := { a := 19, cp := 11, j := 0, c := 11, twoK := 4 }, P := 19, k := 14 }], [{ f := { a := 19, cp := 19, j := 0, c := 19, twoK := 4 }, P := 19, k := 15 }], [], [{ f := { a := 7, cp := 19, j := 1, c := 38, twoK := 8 }, P := 19, k := 17 }], [{ f := { a := 19, cp := 5, j := 0, c := 5, twoK := 4 }, P := 19, k := 18 }]],
    a13 := [false, false, false, false, true, true, false, true, false, true, true, true, true],
    a17 := [false, true, true, true, true, true, false, true, true, false, true, false, true, true, true, true, false],
    a19 := [true, true, true, true, false, true, true, true, false, true, false, false, true, true, false, false, true, false, false] }

set_option maxRecDepth 400000 in
def class33 : Class4 :=
  { s := 7921,
    f13 := [[], [], [{ f := { a := 15, cp := 13, j := 1, c := 26, twoK := 8 }, P := 13, k := 2 }], [], [{ f := { a := 39, cp := 1, j := 1, c := 2, twoK := 8 }, P := 13, k := 4 }], [{ f := { a := 455, cp := 3, j := 1, c := 6, twoK := 8 }, P := 13, k := 5 }], [], [], [{ f := { a := 39, cp := 5, j := 0, c := 5, twoK := 4 }, P := 13, k := 8 }], [], [{ f := { a := 15, cp := 13, j := 1, c := 26, twoK := 8 }, P := 13, k := 10 }], [], []],
    f17 := [[], [], [{ f := { a := 3, cp := 17, j := 0, c := 17, twoK := 4 }, P := 17, k := 2 }], [], [], [{ f := { a := 7, cp := 17, j := 1, c := 34, twoK := 8 }, P := 17, k := 5 }], [], [], [], [], [], [], [{ f := { a := 119, cp := 5, j := 2, c := 20, twoK := 8 }, P := 17, k := 12 }], [{ f := { a := 3, cp := 17, j := 0, c := 17, twoK := 4 }, P := 17, k := 13 }], [], [], []],
    f19 := [[], [], [], [], [], [], [{ f := { a := 19, cp := 1, j := 0, c := 1, twoK := 4 }, P := 19, k := 6 }], [], [{ f := { a := 11, cp := 19, j := 0, c := 19, twoK := 4 }, P := 19, k := 8 }], [{ f := { a := 95, cp := 3, j := 1, c := 6, twoK := 8 }, P := 19, k := 9 }], [], [], [], [{ f := { a := 19, cp := 19, j := 0, c := 19, twoK := 4 }, P := 19, k := 13 }], [], [{ f := { a := 7, cp := 19, j := 2, c := 76, twoK := 8 }, P := 19, k := 15 }], [{ f := { a := 19, cp := 5, j := 0, c := 5, twoK := 4 }, P := 19, k := 16 }], [], []],
    a13 := [true, true, false, true, false, false, true, true, false, true, false, true, true],
    a17 := [true, true, false, true, true, false, true, true, true, true, true, true, false, false, true, true, true],
    a19 := [true, true, true, true, true, true, false, true, false, false, true, true, true, false, true, false, false, true, true] }

set_option maxRecDepth 400000 in
def class34 : Class4 :=
  { s := 8089,
    f13 := [[], [{ f := { a := 39, cp := 13, j := 1, c := 26, twoK := 8 }, P := 13, k := 1 }], [], [{ f := { a := 143, cp := 21, j := 0, c := 21, twoK := 4 }, P := 13, k := 3 }], [], [], [], [], [{ f := { a := 39, cp := 1, j := 1, c := 2, twoK := 8 }, P := 13, k := 8 }], [{ f := { a := 11, cp := 65, j := 0, c := 65, twoK := 4 }, P := 13, k := 9 }], [], [], [{ f := { a := 7, cp := 13, j := 0, c := 13, twoK := 4 }, P := 13, k := 12 }]],
    f17 := [[{ f := { a := 3, cp := 17, j := 0, c := 17, twoK := 4 }, P := 17, k := 0 }], [], [], [{ f := { a := 51, cp := 11, j := 0, c := 11, twoK := 4 }, P := 17, k := 3 }], [], [], [{ f := { a := 3, cp := 17, j := 0, c := 17, twoK := 4 }, P := 17, k := 6 }], [], [], [{ f := { a := 7, cp := 17, j := 1, c := 34, twoK := 8 }, P := 17, k := 9 }], [], [], [], [{ f := { a := 255, cp := 7, j := 1, c := 14, twoK := 8 }, P := 17, k := 13 }], [], [], []],
    f19 := [[{ f := { a := 95, cp := 11, j := 2, c := 44, twoK := 8 }, P := 19, k := 0 }], [], [], [], [{ f := { a := 19, cp := 19, j := 0, c := 19, twoK := 4 }, P := 19, k := 4 }], [], [{ f := { a := 7, cp := 19, j := 2, c := 76, twoK := 8 }, P := 19, k := 6 }], [], [], [], [], [], [], [], [{ f := { a := 95, cp := 1, j := 2, c := 4, twoK := 8 }, P := 19, k := 14 }], [], [{ f := { a := 19, cp := 1, j := 0, c := 1, twoK := 4 }, P := 19, k := 16 }], [], [{ f := { a := 11, cp := 285, j := 0, c := 285, twoK := 4 }, P := 19, k := 18 }]],
    a13 := [true, false, true, false, true, true, true, true, false, false, true, true, false],
    a17 := [false, true, true, false, true, true, false, true, true, false, true, true, true, false, true, true, true],
    a19 := [false, true, true, true, false, true, false, true, true, true, true, true, true, true, false, true, false, true, false] }

set_option maxRecDepth 400000 in
def class35 : Class4 :=
  { s := 8761,
    f13 := [[], [], [{ f := { a := 39, cp := 5, j := 0, c := 5, twoK := 4 }, P := 13, k := 2 }], [], [{ f := { a := 15, cp := 13, j := 1, c := 26, twoK := 8 }, P := 13, k := 4 }], [], [], [], [], [{ f := { a := 15, cp := 13, j := 1, c := 26, twoK := 8 }, P := 13, k := 9 }], [{ f := { a := 39, cp := 11, j := 0, c := 11, twoK := 4 }, P := 13, k := 10 }], [{ f := { a := 39, cp := 1, j := 1, c := 2, twoK := 8 }, P := 13, k := 11 }], [{ f := { a := 455, cp := 3, j := 1, c := 6, twoK := 8 }, P := 13, k := 12 }]],
    f17 := [[{ f := { a := 11, cp := 51, j := 0, c := 51, twoK := 4 }, P := 17, k := 0 }], [], [], [], [], [{ f := { a := 3, cp := 17, j := 0, c := 17, twoK := 4 }, P := 17, k := 5 }], [], [], [{ f := { a := 7, cp := 17, j := 1, c := 34, twoK := 8 }, P := 17, k := 8 }], [], [], [], [], [], [], [{ f := { a := 119, cp := 5, j := 2, c := 20, twoK := 8 }, P := 17, k := 15 }], [{ f := { a := 3, cp := 17, j := 0, c := 17, twoK := 4 }, P := 17, k := 16 }]],
    f19 := [[], [], [{ f := { a := 95, cp := 3, j := 1, c := 6, twoK := 8 }, P := 19, k := 2 }], [], [], [], [{ f := { a := 19, cp := 19, j := 0, c := 19, twoK := 4 }, P := 19, k := 6 }], [], [{ f := { a := 7, cp := 19, j := 2, c := 76, twoK := 8 }, P := 19, k := 8 }], [{ f := { a := 19, cp := 5, j := 0, c := 5, twoK := 4 }, P := 19, k := 9 }], [], [], [], [], [], [], [], [], [{ f := { a := 19, cp := 1, j := 0, c := 1, twoK := 4 }, P := 19, k := 18 }]],
    a13 := [true, true, false, true, false, true, true, true, true, false, false, false, false],
    a17 := [false, true, true, true, true, false, true, true, false, true, true, true, true, true, true, false, false],
    a19 := [true, true, false, true, true, true, false, true, false, false, true, true, true, true, true, true, true, true, false] }

/-- The thirty six class records, one per residual class modulo 9240. -/
def data4 : List Class4 :=
  [class0, class1, class2, class3, class4, class5, class6, class7, class8, class9, class10, class11, class12, class13, class14, class15, class16, class17, class18, class19, class20, class21, class22, class23, class24, class25, class26, class27, class28, class29, class30, class31, class32, class33, class34, class35]

/-- The residue certificate: the three congruences of the unified layer law
    at the residue r. -/
abbrev Cond4 (f : Fam4) (r : Nat) : Prop :=
  (r + f.a) % f.twoK = 0 ∧ (r + 4 * f.c) % f.a = 0 ∧ (r * (r + f.a)) % f.cp = 0

/-- The facts of a progression of a base class s: the family is admissible,
    the period divides 4199, every modulus of the certificate divides the
    step 9240 * P of the progression, the certificate holds at the start of
    the progression, and the layer and the power are consistent. -/
abbrev ProgFacts (s : Nat) (p : Prog4) : Prop :=
  0 < p.f.a ∧ 0 < p.f.cp ∧ p.f.cp % 2 = 1 ∧ p.k < p.P ∧ p.P ∣ 4199 ∧
  (9240 * p.P) % p.f.twoK = 0 ∧ (9240 * p.P) % p.f.a = 0 ∧ (9240 * p.P) % p.f.cp = 0 ∧
  Cond4 p.f (s + 9240 * p.k) ∧ p.f.c = 2 ^ p.f.j * p.f.cp ∧ p.f.twoK = 2 ^ ((p.f.j + 5) / 2)

-- Every base class has a record.
set_option maxRecDepth 400000 in
theorem data4_classes : ∀ s ∈ residualClasses, ∃ d ∈ data4, d.s = s := by
  decide

-- The shapes of the tables of every record.
set_option maxRecDepth 400000 in
theorem data4_shapes : ∀ d ∈ data4,
    d.f13.length = 13 ∧ d.f17.length = 17 ∧ d.f19.length = 19 ∧
    d.a13.length = 13 ∧ d.a17.length = 17 ∧ d.a19.length = 19 := by
  decide

/-- A member of an indexed list of lists lies in one of the lists. -/
theorem mem_of_getD {α : Type} : ∀ (l : List (List α)) (t : Nat) (p : α), p ∈ l.getD t [] → ∃ g, g ∈ l ∧ p ∈ g := by
  intro l
  induction l with
  | nil => intro t p h; simp at h
  | cons g gs ih =>
    intro t p h
    cases t with
    | zero => exact ⟨g, List.mem_cons_self, h⟩
    | succ t =>
      obtain ⟨g', hg', hp⟩ := ih t p h
      exact ⟨g', List.mem_cons_of_mem g hg', hp⟩

-- The facts of every face progression stored in the records.
set_option maxRecDepth 400000 in
theorem facts13 : ∀ d ∈ data4, ∀ g ∈ d.f13, ∀ p ∈ g, ProgFacts d.s p := by
  decide

set_option maxRecDepth 400000 in
theorem facts17 : ∀ d ∈ data4, ∀ g ∈ d.f17, ∀ p ∈ g, ProgFacts d.s p := by
  decide

set_option maxRecDepth 400000 in
theorem facts19 : ∀ d ∈ data4, ∀ g ∈ d.f19, ∀ p ∈ g, ProgFacts d.s p := by
  decide

-- Every residue that is not allowed has its own face progression.
set_option maxRecDepth 400000 in
theorem face_complete13 : ∀ d ∈ data4, ∀ t < 13, d.a13.getD t false = false →
    ∃ p, p ∈ d.f13.getD t ([] : List Prog4) ∧ p.P = 13 ∧ p.k = t := by
  decide

set_option maxRecDepth 400000 in
theorem face_complete17 : ∀ d ∈ data4, ∀ t < 17, d.a17.getD t false = false →
    ∃ p, p ∈ d.f17.getD t ([] : List Prog4) ∧ p.P = 17 ∧ p.k = t := by
  decide

set_option maxRecDepth 400000 in
theorem face_complete19 : ∀ d ∈ data4, ∀ t < 19, d.a19.getD t false = false →
    ∃ p, p ∈ d.f19.getD t ([] : List Prog4) ∧ p.P = 19 ∧ p.k = t := by
  decide

-- The face progressions stored in the records are 577 in total (progressions
-- with the same period and offset are stored once).
set_option maxRecDepth 400000 in
theorem prog_count4 :
    (data4.flatMap (fun d => d.f13.flatMap id ++ d.f17.flatMap id ++ d.f19.flatMap id)).length = 577 := by
  decide

-- The tables hold 1187 allowed residues in total.
set_option maxRecDepth 400000 in
theorem table_count4 :
    (data4.flatMap (fun d => d.a13 ++ d.a17 ++ d.a19)).count true = 1187 := by
  decide

#print axioms data4_classes
#print axioms data4_shapes
#print axioms mem_of_getD
#print axioms facts13
#print axioms facts17
#print axioms facts19
#print axioms face_complete13
#print axioms face_complete17
#print axioms face_complete19
#print axioms prog_count4
#print axioms table_count4

end Nine.Stage4Data
