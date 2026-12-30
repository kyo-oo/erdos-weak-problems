import Proofs.Stage12

/- Stage 13: the prime 59 by faces (Proofs/Faces.lean).

   The records store 329 face progressions and the tables hold 1795
   allowed residues modulo 59. An integer is undecided after stage 13 when it
   is undecided after stage 12 and the residue of its index modulo 59 is
   allowed for its base class. Every integer at least two that is not undecided
   after stage 13 is solvable, and a least counterexample is undecided after
   stage 13. Every statement is unconditional. -/
namespace Nine.Stage13
open Nine.Fractions Nine.Straus Nine.Cover Nine.Faces Nine.Stage4Data Nine.Stage12

-- The thirty six records of the prime 59.
set_option maxRecDepth 400000 in
def rec13_0 : FaceRec :=
  { s := 1,
    a := [true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, false, true, true, true, true, true, false, true, false, true, true, true, true, false, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, false, true],
    f := [[], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 59, j := 0, c := 59, twoK := 4 }, P := 59, k := 13 }], [], [], [], [], [{ f := { a := 3, cp := 59, j := 0, c := 59, twoK := 4 }, P := 59, k := 18 }], [], [], [], [], [], [{ f := { a := 59, cp := 5, j := 0, c := 5, twoK := 4 }, P := 59, k := 24 }], [], [{ f := { a := 7, cp := 59, j := 2, c := 236, twoK := 8 }, P := 59, k := 26 }], [], [], [], [], [{ f := { a := 59, cp := 1, j := 0, c := 1, twoK := 4 }, P := 59, k := 31 }], [], [], [], [], [{ f := { a := 59, cp := 15, j := 0, c := 15, twoK := 4 }, P := 59, k := 36 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 15, cp := 59, j := 2, c := 236, twoK := 8 }, P := 59, k := 52 }], [], [], [], [], [{ f := { a := 59, cp := 3, j := 0, c := 3, twoK := 4 }, P := 59, k := 57 }], []] }

set_option maxRecDepth 400000 in
def rec13_1 : FaceRec :=
  { s := 169,
    a := [true, true, true, true, true, true, true, true, false, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, false, true, false, true, true, true, true, false, true, true, true, true, true, true, true, false, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true],
    f := [[], [], [], [], [], [], [], [], [{ f := { a := 15, cp := 59, j := 0, c := 59, twoK := 4 }, P := 59, k := 8 }], [], [], [], [], [{ f := { a := 59, cp := 3, j := 0, c := 3, twoK := 4 }, P := 59, k := 13 }], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 295, cp := 1, j := 2, c := 4, twoK := 8 }, P := 59, k := 26 }], [], [{ f := { a := 3, cp := 59, j := 0, c := 59, twoK := 4 }, P := 59, k := 28 }], [], [], [], [], [{ f := { a := 3, cp := 59, j := 0, c := 59, twoK := 4 }, P := 59, k := 33 }], [], [], [], [], [], [], [], [{ f := { a := 7, cp := 59, j := 2, c := 236, twoK := 8 }, P := 59, k := 41 }], [], [], [], [], [{ f := { a := 59, cp := 1, j := 0, c := 1, twoK := 4 }, P := 59, k := 46 }], [], [], [], [], [], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec13_2 : FaceRec :=
  { s := 289,
    a := [true, true, true, false, true, false, true, true, true, true, false, true, true, true, true, true, true, true, false, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, false, false, true, true, true, true, true, true, true, true],
    f := [[], [], [], [{ f := { a := 295, cp := 1, j := 2, c := 4, twoK := 8 }, P := 59, k := 3 }], [], [{ f := { a := 3, cp := 59, j := 0, c := 59, twoK := 4 }, P := 59, k := 5 }], [], [], [], [], [{ f := { a := 3, cp := 59, j := 0, c := 59, twoK := 4 }, P := 59, k := 10 }], [], [], [], [], [], [], [], [{ f := { a := 7, cp := 59, j := 0, c := 59, twoK := 4 }, P := 59, k := 18 }], [], [], [], [], [{ f := { a := 59, cp := 1, j := 0, c := 1, twoK := 4 }, P := 59, k := 23 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 15, cp := 59, j := 0, c := 59, twoK := 4 }, P := 59, k := 44 }], [], [], [], [], [{ f := { a := 59, cp := 3, j := 0, c := 3, twoK := 4 }, P := 59, k := 49 }], [{ f := { a := 35, cp := 59, j := 0, c := 59, twoK := 4 }, P := 59, k := 50 }], [], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec13_3 : FaceRec :=
  { s := 361,
    a := [true, true, true, false, true, true, true, true, false, true, true, true, true, true, false, true, false, true, true, true, true, false, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, true, true, false, true, false, true, true, false, true, false, true, true, false, true, true, true, true, true, true, true, true],
    f := [[], [], [], [{ f := { a := 3, cp := 59, j := 0, c := 59, twoK := 4 }, P := 59, k := 3 }], [], [], [], [], [{ f := { a := 3, cp := 59, j := 0, c := 59, twoK := 4 }, P := 59, k := 8 }], [], [], [], [], [], [{ f := { a := 59, cp := 5, j := 0, c := 5, twoK := 4 }, P := 59, k := 14 }], [], [{ f := { a := 7, cp := 59, j := 1, c := 118, twoK := 8 }, P := 59, k := 16 }], [], [], [], [], [{ f := { a := 59, cp := 1, j := 0, c := 1, twoK := 4 }, P := 59, k := 21 }], [], [], [], [], [{ f := { a := 59, cp := 15, j := 0, c := 15, twoK := 4 }, P := 59, k := 26 }], [], [], [], [], [], [{ f := { a := 1239, cp := 5, j := 2, c := 20, twoK := 8 }, P := 59, k := 32 }], [], [], [], [], [], [], [], [{ f := { a := 59, cp := 7, j := 0, c := 7, twoK := 4 }, P := 59, k := 40 }], [], [{ f := { a := 15, cp := 59, j := 2, c := 236, twoK := 8 }, P := 59, k := 42 }], [], [], [{ f := { a := 59, cp := 21, j := 0, c := 21, twoK := 4 }, P := 59, k := 45 }], [], [{ f := { a := 59, cp := 3, j := 0, c := 3, twoK := 4 }, P := 59, k := 47 }], [], [], [{ f := { a := 59, cp := 35, j := 0, c := 35, twoK := 4 }, P := 59, k := 50 }], [], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec13_4 : FaceRec :=
  { s := 529,
    a := [true, false, true, false, true, true, true, true, true, true, true, true, true, true, true, true, false, true, false, true, true, true, true, false, true, true, true, true, true, true, true, false, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, false, true],
    f := [[], [{ f := { a := 59, cp := 21, j := 0, c := 21, twoK := 4 }, P := 59, k := 1 }], [], [{ f := { a := 59, cp := 3, j := 0, c := 3, twoK := 4 }, P := 59, k := 3 }], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 295, cp := 1, j := 2, c := 4, twoK := 8 }, P := 59, k := 16 }], [], [{ f := { a := 3, cp := 59, j := 0, c := 59, twoK := 4 }, P := 59, k := 18 }], [], [], [], [], [{ f := { a := 3, cp := 59, j := 0, c := 59, twoK := 4 }, P := 59, k := 23 }], [], [], [], [], [], [], [], [{ f := { a := 7, cp := 59, j := 1, c := 118, twoK := 8 }, P := 59, k := 31 }], [], [], [], [], [{ f := { a := 59, cp := 1, j := 0, c := 1, twoK := 4 }, P := 59, k := 36 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 59, cp := 7, j := 0, c := 7, twoK := 4 }, P := 59, k := 55 }], [], [{ f := { a := 15, cp := 59, j := 0, c := 59, twoK := 4 }, P := 59, k := 57 }], []] }

set_option maxRecDepth 400000 in
def rec13_5 : FaceRec :=
  { s := 841,
    a := [true, true, true, true, true, true, true, true, true, false, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, false, true, true, true, true, true, false, true, false, true, true, true, true, false, true, true, true, true, false, true, true, true, true, true, true],
    f := [[], [], [], [], [], [], [], [], [], [{ f := { a := 15, cp := 59, j := 2, c := 236, twoK := 8 }, P := 59, k := 9 }], [], [], [], [], [{ f := { a := 59, cp := 3, j := 0, c := 3, twoK := 4 }, P := 59, k := 14 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 59, j := 0, c := 59, twoK := 4 }, P := 59, k := 29 }], [], [], [], [], [{ f := { a := 3, cp := 59, j := 0, c := 59, twoK := 4 }, P := 59, k := 34 }], [], [], [], [], [], [{ f := { a := 59, cp := 5, j := 0, c := 5, twoK := 4 }, P := 59, k := 40 }], [], [{ f := { a := 7, cp := 59, j := 2, c := 236, twoK := 8 }, P := 59, k := 42 }], [], [], [], [], [{ f := { a := 59, cp := 1, j := 0, c := 1, twoK := 4 }, P := 59, k := 47 }], [], [], [], [], [{ f := { a := 59, cp := 15, j := 0, c := 15, twoK := 4 }, P := 59, k := 52 }], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec13_6 : FaceRec :=
  { s := 961,
    a := [true, true, true, true, true, true, false, true, true, true, true, false, true, true, true, true, true, false, true, false, true, true, true, true, false, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, false, true, true, true, true, true, true, true, true],
    f := [[], [], [], [], [], [], [{ f := { a := 3, cp := 59, j := 0, c := 59, twoK := 4 }, P := 59, k := 6 }], [], [], [], [], [{ f := { a := 3, cp := 59, j := 0, c := 59, twoK := 4 }, P := 59, k := 11 }], [], [], [], [], [], [{ f := { a := 59, cp := 5, j := 0, c := 5, twoK := 4 }, P := 59, k := 17 }], [], [{ f := { a := 7, cp := 59, j := 0, c := 59, twoK := 4 }, P := 59, k := 19 }], [], [], [], [], [{ f := { a := 59, cp := 1, j := 0, c := 1, twoK := 4 }, P := 59, k := 24 }], [], [], [], [], [{ f := { a := 59, cp := 15, j := 0, c := 15, twoK := 4 }, P := 59, k := 29 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 15, cp := 59, j := 2, c := 236, twoK := 8 }, P := 59, k := 45 }], [], [], [], [], [{ f := { a := 59, cp := 3, j := 0, c := 3, twoK := 4 }, P := 59, k := 50 }], [], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec13_7 : FaceRec :=
  { s := 1201,
    a := [true, true, false, true, false, true, true, false, true, true, true, false, true, true, true, true, true, true, true, false, true, true, true, true, false, true, true, true, true, true, false, true, false, true, true, true, true, false, true, true, true, true, false, true, true, true, true, true, false, false, true, true, true, true, true, true, false, true, false],
    f := [[], [], [{ f := { a := 59, cp := 21, j := 0, c := 21, twoK := 4 }, P := 59, k := 2 }], [], [{ f := { a := 59, cp := 3, j := 0, c := 3, twoK := 4 }, P := 59, k := 4 }], [], [], [{ f := { a := 59, cp := 35, j := 0, c := 35, twoK := 4 }, P := 59, k := 7 }], [], [], [], [{ f := { a := 55, cp := 59, j := 2, c := 236, twoK := 8 }, P := 59, k := 11 }], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 59, j := 0, c := 59, twoK := 4 }, P := 59, k := 19 }], [], [], [], [], [{ f := { a := 3, cp := 59, j := 0, c := 59, twoK := 4 }, P := 59, k := 24 }], [], [], [], [], [], [{ f := { a := 59, cp := 5, j := 0, c := 5, twoK := 4 }, P := 59, k := 30 }], [], [{ f := { a := 7, cp := 59, j := 1, c := 118, twoK := 8 }, P := 59, k := 32 }], [], [], [], [], [{ f := { a := 59, cp := 1, j := 0, c := 1, twoK := 4 }, P := 59, k := 37 }], [], [], [], [], [{ f := { a := 59, cp := 15, j := 0, c := 15, twoK := 4 }, P := 59, k := 42 }], [], [], [], [], [], [{ f := { a := 1239, cp := 5, j := 2, c := 20, twoK := 8 }, P := 59, k := 48 }], [{ f := { a := 295, cp := 11, j := 0, c := 11, twoK := 4 }, P := 59, k := 49 }], [], [], [], [], [], [], [{ f := { a := 59, cp := 7, j := 0, c := 7, twoK := 4 }, P := 59, k := 56 }], [], [{ f := { a := 15, cp := 59, j := 2, c := 236, twoK := 8 }, P := 59, k := 58 }]] }

set_option maxRecDepth 400000 in
def rec13_8 : FaceRec :=
  { s := 1369,
    a := [true, true, true, true, true, true, true, true, true, true, true, true, false, true, false, true, true, false, true, false, true, true, true, true, true, true, true, true, true, true, true, true, false, true, false, true, true, true, true, false, true, true, true, true, true, true, true, false, true, true, true, true, false, true, true, true, true, true, true],
    f := [[], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 59, cp := 7, j := 0, c := 7, twoK := 4 }, P := 59, k := 12 }], [], [{ f := { a := 15, cp := 59, j := 0, c := 59, twoK := 4 }, P := 59, k := 14 }], [], [], [{ f := { a := 59, cp := 21, j := 0, c := 21, twoK := 4 }, P := 59, k := 17 }], [], [{ f := { a := 59, cp := 3, j := 0, c := 3, twoK := 4 }, P := 59, k := 19 }], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 295, cp := 1, j := 2, c := 4, twoK := 8 }, P := 59, k := 32 }], [], [{ f := { a := 3, cp := 59, j := 0, c := 59, twoK := 4 }, P := 59, k := 34 }], [], [], [], [], [{ f := { a := 3, cp := 59, j := 0, c := 59, twoK := 4 }, P := 59, k := 39 }], [], [], [], [], [], [], [], [{ f := { a := 7, cp := 59, j := 1, c := 118, twoK := 8 }, P := 59, k := 47 }], [], [], [], [], [{ f := { a := 59, cp := 1, j := 0, c := 1, twoK := 4 }, P := 59, k := 52 }], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec13_9 : FaceRec :=
  { s := 1681,
    a := [true, true, true, true, false, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, false, true, true, true, true, true, false, true, false],
    f := [[], [], [], [], [{ f := { a := 59, cp := 1, j := 0, c := 1, twoK := 4 }, P := 59, k := 4 }], [], [], [], [], [{ f := { a := 59, cp := 15, j := 0, c := 15, twoK := 4 }, P := 59, k := 9 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 15, cp := 59, j := 2, c := 236, twoK := 8 }, P := 59, k := 25 }], [], [], [], [], [{ f := { a := 59, cp := 3, j := 0, c := 3, twoK := 4 }, P := 59, k := 30 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 59, j := 0, c := 59, twoK := 4 }, P := 59, k := 45 }], [], [], [], [], [{ f := { a := 3, cp := 59, j := 0, c := 59, twoK := 4 }, P := 59, k := 50 }], [], [], [], [], [], [{ f := { a := 59, cp := 5, j := 0, c := 5, twoK := 4 }, P := 59, k := 56 }], [], [{ f := { a := 7, cp := 59, j := 2, c := 236, twoK := 8 }, P := 59, k := 58 }]] }

set_option maxRecDepth 400000 in
def rec13_10 : FaceRec :=
  { s := 1849,
    a := [true, false, true, true, true, true, false, true, true, true, true, true, true, true, false, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, false],
    f := [[], [{ f := { a := 3, cp := 59, j := 0, c := 59, twoK := 4 }, P := 59, k := 1 }], [], [], [], [], [{ f := { a := 3, cp := 59, j := 0, c := 59, twoK := 4 }, P := 59, k := 6 }], [], [], [], [], [], [], [], [{ f := { a := 7, cp := 59, j := 2, c := 236, twoK := 8 }, P := 59, k := 14 }], [], [], [], [], [{ f := { a := 59, cp := 1, j := 0, c := 1, twoK := 4 }, P := 59, k := 19 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 15, cp := 59, j := 0, c := 59, twoK := 4 }, P := 59, k := 40 }], [], [], [], [], [{ f := { a := 59, cp := 3, j := 0, c := 3, twoK := 4 }, P := 59, k := 45 }], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 295, cp := 1, j := 2, c := 4, twoK := 8 }, P := 59, k := 58 }]] }

set_option maxRecDepth 400000 in
def rec13_11 : FaceRec :=
  { s := 2041,
    a := [true, true, false, true, true, false, true, true, true, true, true, true, true, false, true, false, true, true, false, true, false, true, true, false, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, false, true, true, true, true, true, false, true, false, true, true, true, true, false, true, true, true, true, false],
    f := [[], [], [{ f := { a := 11, cp := 59, j := 0, c := 59, twoK := 4 }, P := 59, k := 2 }], [], [], [{ f := { a := 1239, cp := 5, j := 2, c := 20, twoK := 8 }, P := 59, k := 5 }], [], [], [], [], [], [], [], [{ f := { a := 59, cp := 7, j := 0, c := 7, twoK := 4 }, P := 59, k := 13 }], [], [{ f := { a := 15, cp := 59, j := 2, c := 236, twoK := 8 }, P := 59, k := 15 }], [], [], [{ f := { a := 59, cp := 21, j := 0, c := 21, twoK := 4 }, P := 59, k := 18 }], [], [{ f := { a := 59, cp := 3, j := 0, c := 3, twoK := 4 }, P := 59, k := 20 }], [], [], [{ f := { a := 59, cp := 35, j := 0, c := 35, twoK := 4 }, P := 59, k := 23 }], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 59, j := 0, c := 59, twoK := 4 }, P := 59, k := 35 }], [], [], [], [], [{ f := { a := 3, cp := 59, j := 0, c := 59, twoK := 4 }, P := 59, k := 40 }], [], [], [], [], [], [{ f := { a := 59, cp := 5, j := 0, c := 5, twoK := 4 }, P := 59, k := 46 }], [], [{ f := { a := 7, cp := 59, j := 1, c := 118, twoK := 8 }, P := 59, k := 48 }], [], [], [], [], [{ f := { a := 59, cp := 1, j := 0, c := 1, twoK := 4 }, P := 59, k := 53 }], [], [], [], [], [{ f := { a := 59, cp := 15, j := 0, c := 15, twoK := 4 }, P := 59, k := 58 }]] }

set_option maxRecDepth 400000 in
def rec13_12 : FaceRec :=
  { s := 2209,
    a := [true, true, true, true, false, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, false, true, true, false, true, false, true, true, true, true, true, true, true, true, true, true, true, true, false, true, false, true, true, true, true, false, true, true, true],
    f := [[], [], [], [], [{ f := { a := 7, cp := 59, j := 1, c := 118, twoK := 8 }, P := 59, k := 4 }], [], [], [], [], [{ f := { a := 59, cp := 1, j := 0, c := 1, twoK := 4 }, P := 59, k := 9 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 59, cp := 7, j := 0, c := 7, twoK := 4 }, P := 59, k := 28 }], [], [{ f := { a := 15, cp := 59, j := 0, c := 59, twoK := 4 }, P := 59, k := 30 }], [], [], [{ f := { a := 59, cp := 21, j := 0, c := 21, twoK := 4 }, P := 59, k := 33 }], [], [{ f := { a := 59, cp := 3, j := 0, c := 3, twoK := 4 }, P := 59, k := 35 }], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 295, cp := 1, j := 2, c := 4, twoK := 8 }, P := 59, k := 48 }], [], [{ f := { a := 3, cp := 59, j := 0, c := 59, twoK := 4 }, P := 59, k := 50 }], [], [], [], [], [{ f := { a := 3, cp := 59, j := 0, c := 59, twoK := 4 }, P := 59, k := 55 }], [], [], []] }

set_option maxRecDepth 400000 in
def rec13_13 : FaceRec :=
  { s := 2521,
    a := [true, true, false, true, true, true, true, false, true, true, true, true, true, false, true, false, true, true, true, true, false, true, true, true, true, false, true, true, true, true, true, true, false, true, true, false, true, true, true, true, true, false, true, true, true, true, false, true, true, true, true, true, true, false, true, true, true, true, true],
    f := [[], [], [{ f := { a := 3, cp := 59, j := 0, c := 59, twoK := 4 }, P := 59, k := 2 }], [], [], [], [], [{ f := { a := 3, cp := 59, j := 0, c := 59, twoK := 4 }, P := 59, k := 7 }], [], [], [], [], [], [{ f := { a := 59, cp := 5, j := 0, c := 5, twoK := 4 }, P := 59, k := 13 }], [], [{ f := { a := 7, cp := 59, j := 2, c := 236, twoK := 8 }, P := 59, k := 15 }], [], [], [], [], [{ f := { a := 59, cp := 1, j := 0, c := 1, twoK := 4 }, P := 59, k := 20 }], [], [], [], [], [{ f := { a := 59, cp := 15, j := 0, c := 15, twoK := 4 }, P := 59, k := 25 }], [], [], [], [], [], [], [{ f := { a := 295, cp := 11, j := 0, c := 11, twoK := 4 }, P := 59, k := 32 }], [], [], [{ f := { a := 231, cp := 59, j := 2, c := 236, twoK := 8 }, P := 59, k := 35 }], [], [], [], [], [], [{ f := { a := 15, cp := 59, j := 2, c := 236, twoK := 8 }, P := 59, k := 41 }], [], [], [], [], [{ f := { a := 59, cp := 3, j := 0, c := 3, twoK := 4 }, P := 59, k := 46 }], [], [], [], [], [], [], [{ f := { a := 55, cp := 59, j := 2, c := 236, twoK := 8 }, P := 59, k := 53 }], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec13_14 : FaceRec :=
  { s := 2641,
    a := [true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, false, true, true, true, true, true, false, true, false, true, true, true, true, false, true, true],
    f := [[], [], [{ f := { a := 59, cp := 15, j := 0, c := 15, twoK := 4 }, P := 59, k := 2 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 15, cp := 59, j := 2, c := 236, twoK := 8 }, P := 59, k := 18 }], [], [], [], [], [{ f := { a := 59, cp := 3, j := 0, c := 3, twoK := 4 }, P := 59, k := 23 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 59, j := 0, c := 59, twoK := 4 }, P := 59, k := 38 }], [], [], [], [], [{ f := { a := 3, cp := 59, j := 0, c := 59, twoK := 4 }, P := 59, k := 43 }], [], [], [], [], [], [{ f := { a := 59, cp := 5, j := 0, c := 5, twoK := 4 }, P := 59, k := 49 }], [], [{ f := { a := 7, cp := 59, j := 0, c := 59, twoK := 4 }, P := 59, k := 51 }], [], [], [], [], [{ f := { a := 59, cp := 1, j := 0, c := 1, twoK := 4 }, P := 59, k := 56 }], [], []] }

set_option maxRecDepth 400000 in
def rec13_15 : FaceRec :=
  { s := 2689,
    a := [true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, false, true, false, true, true, true, true, false, true, true, true, true, true, true, true, false, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true],
    f := [[], [], [{ f := { a := 59, cp := 3, j := 0, c := 3, twoK := 4 }, P := 59, k := 2 }], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 295, cp := 1, j := 2, c := 4, twoK := 8 }, P := 59, k := 15 }], [], [{ f := { a := 3, cp := 59, j := 0, c := 59, twoK := 4 }, P := 59, k := 17 }], [], [], [], [], [{ f := { a := 3, cp := 59, j := 0, c := 59, twoK := 4 }, P := 59, k := 22 }], [], [], [], [], [], [], [], [{ f := { a := 7, cp := 59, j := 2, c := 236, twoK := 8 }, P := 59, k := 30 }], [], [], [], [], [{ f := { a := 59, cp := 1, j := 0, c := 1, twoK := 4 }, P := 59, k := 35 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 15, cp := 59, j := 0, c := 59, twoK := 4 }, P := 59, k := 56 }], [], []] }

set_option maxRecDepth 400000 in
def rec13_16 : FaceRec :=
  { s := 2809,
    a := [true, true, true, true, true, true, true, false, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, false, false, true, true, true, true, true, true, true, true, true, true, true, false, true, false, true, true, true, true, false],
    f := [[], [], [], [], [], [], [], [{ f := { a := 7, cp := 59, j := 0, c := 59, twoK := 4 }, P := 59, k := 7 }], [], [], [], [], [{ f := { a := 59, cp := 1, j := 0, c := 1, twoK := 4 }, P := 59, k := 12 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 15, cp := 59, j := 0, c := 59, twoK := 4 }, P := 59, k := 33 }], [], [], [], [], [{ f := { a := 59, cp := 3, j := 0, c := 3, twoK := 4 }, P := 59, k := 38 }], [{ f := { a := 35, cp := 59, j := 0, c := 59, twoK := 4 }, P := 59, k := 39 }], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 295, cp := 1, j := 2, c := 4, twoK := 8 }, P := 59, k := 51 }], [], [{ f := { a := 3, cp := 59, j := 0, c := 59, twoK := 4 }, P := 59, k := 53 }], [], [], [], [], [{ f := { a := 3, cp := 59, j := 0, c := 59, twoK := 4 }, P := 59, k := 58 }]] }

set_option maxRecDepth 400000 in
def rec13_17 : FaceRec :=
  { s := 3361,
    a := [true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, false, true, true, true, true, true, false, true, false, true, true, true, true, false, true, true, true, true, false, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, false, true],
    f := [[], [], [], [{ f := { a := 59, cp := 3, j := 0, c := 3, twoK := 4 }, P := 59, k := 3 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 59, j := 0, c := 59, twoK := 4 }, P := 59, k := 18 }], [], [], [], [], [{ f := { a := 3, cp := 59, j := 0, c := 59, twoK := 4 }, P := 59, k := 23 }], [], [], [], [], [], [{ f := { a := 59, cp := 5, j := 0, c := 5, twoK := 4 }, P := 59, k := 29 }], [], [{ f := { a := 7, cp := 59, j := 2, c := 236, twoK := 8 }, P := 59, k := 31 }], [], [], [], [], [{ f := { a := 59, cp := 1, j := 0, c := 1, twoK := 4 }, P := 59, k := 36 }], [], [], [], [], [{ f := { a := 59, cp := 15, j := 0, c := 15, twoK := 4 }, P := 59, k := 41 }], [], [], [{ f := { a := 11, cp := 59, j := 0, c := 59, twoK := 4 }, P := 59, k := 44 }], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 15, cp := 59, j := 2, c := 236, twoK := 8 }, P := 59, k := 57 }], []] }

set_option maxRecDepth 400000 in
def rec13_18 : FaceRec :=
  { s := 3481,
    a := [false, true, true, true, true, true, false, true, false, true, true, true, true, false, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true],
    f := [[{ f := { a := 3, cp := 59, j := 0, c := 59, twoK := 4 }, P := 59, k := 0 }], [], [], [], [], [], [{ f := { a := 59, cp := 5, j := 0, c := 5, twoK := 4 }, P := 59, k := 6 }], [], [{ f := { a := 7, cp := 59, j := 0, c := 59, twoK := 4 }, P := 59, k := 8 }], [], [], [], [], [{ f := { a := 59, cp := 1, j := 0, c := 1, twoK := 4 }, P := 59, k := 13 }], [], [], [], [], [{ f := { a := 59, cp := 15, j := 0, c := 15, twoK := 4 }, P := 59, k := 18 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 15, cp := 59, j := 2, c := 236, twoK := 8 }, P := 59, k := 34 }], [], [], [], [], [{ f := { a := 59, cp := 3, j := 0, c := 3, twoK := 4 }, P := 59, k := 39 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 59, j := 0, c := 59, twoK := 4 }, P := 59, k := 54 }], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec13_19 : FaceRec :=
  { s := 3529,
    a := [true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, false, false, true, true, true, true, true, true, true, true, true, true, true, false, true, false, true, true, true, true, false, true, true, true, true, true, true, true, false, true, true, true, true, false, true, true, true, true, true, true, true],
    f := [[], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 15, cp := 59, j := 0, c := 59, twoK := 4 }, P := 59, k := 13 }], [], [], [], [], [{ f := { a := 59, cp := 3, j := 0, c := 3, twoK := 4 }, P := 59, k := 18 }], [{ f := { a := 35, cp := 649, j := 0, c := 649, twoK := 4 }, P := 59, k := 19 }], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 295, cp := 1, j := 2, c := 4, twoK := 8 }, P := 59, k := 31 }], [], [{ f := { a := 3, cp := 59, j := 0, c := 59, twoK := 4 }, P := 59, k := 33 }], [], [], [], [], [{ f := { a := 3, cp := 59, j := 0, c := 59, twoK := 4 }, P := 59, k := 38 }], [], [], [], [], [], [], [], [{ f := { a := 7, cp := 59, j := 2, c := 236, twoK := 8 }, P := 59, k := 46 }], [], [], [], [], [{ f := { a := 59, cp := 1, j := 0, c := 1, twoK := 4 }, P := 59, k := 51 }], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec13_20 : FaceRec :=
  { s := 3721,
    a := [true, true, true, true, true, true, true, true, false, true, true, true, true, false, true, true, true, true, true, false, true, false, true, true, true, true, false, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, true, true, false, true, false, true, true, false, true, false, true, true, false, true, true, true],
    f := [[], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 59, j := 0, c := 59, twoK := 4 }, P := 59, k := 8 }], [], [], [], [], [{ f := { a := 3, cp := 59, j := 0, c := 59, twoK := 4 }, P := 59, k := 13 }], [], [], [], [], [], [{ f := { a := 59, cp := 5, j := 0, c := 5, twoK := 4 }, P := 59, k := 19 }], [], [{ f := { a := 7, cp := 59, j := 1, c := 118, twoK := 8 }, P := 59, k := 21 }], [], [], [], [], [{ f := { a := 59, cp := 1, j := 0, c := 1, twoK := 4 }, P := 59, k := 26 }], [], [], [], [], [{ f := { a := 59, cp := 15, j := 0, c := 15, twoK := 4 }, P := 59, k := 31 }], [], [], [], [], [], [{ f := { a := 1239, cp := 5, j := 2, c := 20, twoK := 8 }, P := 59, k := 37 }], [], [], [], [], [], [], [], [{ f := { a := 59, cp := 7, j := 0, c := 7, twoK := 4 }, P := 59, k := 45 }], [], [{ f := { a := 15, cp := 59, j := 2, c := 236, twoK := 8 }, P := 59, k := 47 }], [], [], [{ f := { a := 59, cp := 21, j := 0, c := 21, twoK := 4 }, P := 59, k := 50 }], [], [{ f := { a := 59, cp := 3, j := 0, c := 3, twoK := 4 }, P := 59, k := 52 }], [], [], [{ f := { a := 59, cp := 35, j := 0, c := 35, twoK := 4 }, P := 59, k := 55 }], [], [], []] }

set_option maxRecDepth 400000 in
def rec13_21 : FaceRec :=
  { s := 4321,
    a := [true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, false, true, true, true, true, true, false, true, false, true, true, true, true, false, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, false, true, true, true],
    f := [[], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 59, j := 0, c := 59, twoK := 4 }, P := 59, k := 11 }], [], [], [], [], [{ f := { a := 3, cp := 59, j := 0, c := 59, twoK := 4 }, P := 59, k := 16 }], [], [], [], [], [], [{ f := { a := 59, cp := 5, j := 0, c := 5, twoK := 4 }, P := 59, k := 22 }], [], [{ f := { a := 7, cp := 59, j := 0, c := 59, twoK := 4 }, P := 59, k := 24 }], [], [], [], [], [{ f := { a := 59, cp := 1, j := 0, c := 1, twoK := 4 }, P := 59, k := 29 }], [], [], [], [], [{ f := { a := 59, cp := 15, j := 0, c := 15, twoK := 4 }, P := 59, k := 34 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 15, cp := 59, j := 2, c := 236, twoK := 8 }, P := 59, k := 50 }], [], [], [], [], [{ f := { a := 59, cp := 3, j := 0, c := 3, twoK := 4 }, P := 59, k := 55 }], [], [], []] }

set_option maxRecDepth 400000 in
def rec13_22 : FaceRec :=
  { s := 4489,
    a := [true, true, true, true, true, true, false, true, true, true, true, false, false, true, true, true, true, true, true, true, true, true, true, true, false, true, false, true, true, true, true, false, true, true, true, true, true, true, true, false, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true],
    f := [[], [], [], [], [], [], [{ f := { a := 15, cp := 59, j := 0, c := 59, twoK := 4 }, P := 59, k := 6 }], [], [], [], [], [{ f := { a := 59, cp := 3, j := 0, c := 3, twoK := 4 }, P := 59, k := 11 }], [{ f := { a := 35, cp := 59, j := 0, c := 59, twoK := 4 }, P := 59, k := 12 }], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 295, cp := 1, j := 2, c := 4, twoK := 8 }, P := 59, k := 24 }], [], [{ f := { a := 3, cp := 59, j := 0, c := 59, twoK := 4 }, P := 59, k := 26 }], [], [], [], [], [{ f := { a := 3, cp := 59, j := 0, c := 59, twoK := 4 }, P := 59, k := 31 }], [], [], [], [], [], [], [], [{ f := { a := 7, cp := 59, j := 0, c := 59, twoK := 4 }, P := 59, k := 39 }], [], [], [], [], [{ f := { a := 59, cp := 1, j := 0, c := 1, twoK := 4 }, P := 59, k := 44 }], [], [], [], [], [], [], [], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec13_23 : FaceRec :=
  { s := 5041,
    a := [true, true, false, true, false, true, true, true, true, false, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, false, true, true, true],
    f := [[], [], [{ f := { a := 59, cp := 5, j := 0, c := 5, twoK := 4 }, P := 59, k := 2 }], [], [{ f := { a := 7, cp := 59, j := 2, c := 236, twoK := 8 }, P := 59, k := 4 }], [], [], [], [], [{ f := { a := 59, cp := 1, j := 0, c := 1, twoK := 4 }, P := 59, k := 9 }], [], [], [], [], [{ f := { a := 59, cp := 15, j := 0, c := 15, twoK := 4 }, P := 59, k := 14 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 15, cp := 59, j := 2, c := 236, twoK := 8 }, P := 59, k := 30 }], [], [], [], [], [{ f := { a := 59, cp := 3, j := 0, c := 3, twoK := 4 }, P := 59, k := 35 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 59, j := 0, c := 59, twoK := 4 }, P := 59, k := 50 }], [], [], [], [], [{ f := { a := 3, cp := 59, j := 0, c := 59, twoK := 4 }, P := 59, k := 55 }], [], [], []] }

set_option maxRecDepth 400000 in
def rec13_24 : FaceRec :=
  { s := 5161,
    a := [true, true, true, true, true, true, true, false, true, true, true, true, false, true, true, true, true, true, true, false, true, true, true, true, true, true, true, false, true, true, true, true, false, true, true, true, true, true, false, true, false, true, true, true, true, false, true, true, true, true, false, true, true, true, true, true, true, false, true],
    f := [[], [], [], [], [], [], [], [{ f := { a := 15, cp := 59, j := 2, c := 236, twoK := 8 }, P := 59, k := 7 }], [], [], [], [], [{ f := { a := 59, cp := 3, j := 0, c := 3, twoK := 4 }, P := 59, k := 12 }], [], [], [], [], [], [], [{ f := { a := 55, cp := 59, j := 2, c := 236, twoK := 8 }, P := 59, k := 19 }], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 59, j := 0, c := 59, twoK := 4 }, P := 59, k := 27 }], [], [], [], [], [{ f := { a := 3, cp := 59, j := 0, c := 59, twoK := 4 }, P := 59, k := 32 }], [], [], [], [], [], [{ f := { a := 59, cp := 5, j := 0, c := 5, twoK := 4 }, P := 59, k := 38 }], [], [{ f := { a := 7, cp := 59, j := 0, c := 59, twoK := 4 }, P := 59, k := 40 }], [], [], [], [], [{ f := { a := 59, cp := 1, j := 0, c := 1, twoK := 4 }, P := 59, k := 45 }], [], [], [], [], [{ f := { a := 59, cp := 15, j := 0, c := 15, twoK := 4 }, P := 59, k := 50 }], [], [], [], [], [], [], [{ f := { a := 295, cp := 11, j := 0, c := 11, twoK := 4 }, P := 59, k := 57 }], []] }

set_option maxRecDepth 400000 in
def rec13_25 : FaceRec :=
  { s := 5329,
    a := [true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, false, false, true, true, true, true, true, true, true, true, true, true, true, false, true, false, true, true, true, true, false, true, true, true, true, true, true, true, false, true, true, true],
    f := [[], [{ f := { a := 59, cp := 1, j := 0, c := 1, twoK := 4 }, P := 59, k := 1 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 15, cp := 59, j := 0, c := 59, twoK := 4 }, P := 59, k := 22 }], [], [], [], [], [{ f := { a := 59, cp := 3, j := 0, c := 3, twoK := 4 }, P := 59, k := 27 }], [{ f := { a := 35, cp := 59, j := 0, c := 59, twoK := 4 }, P := 59, k := 28 }], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 295, cp := 1, j := 2, c := 4, twoK := 8 }, P := 59, k := 40 }], [], [{ f := { a := 3, cp := 59, j := 0, c := 59, twoK := 4 }, P := 59, k := 42 }], [], [], [], [], [{ f := { a := 3, cp := 59, j := 0, c := 59, twoK := 4 }, P := 59, k := 47 }], [], [], [], [], [], [], [], [{ f := { a := 7, cp := 59, j := 0, c := 59, twoK := 4 }, P := 59, k := 55 }], [], [], []] }

set_option maxRecDepth 400000 in
def rec13_26 : FaceRec :=
  { s := 5569,
    a := [true, false, true, true, true, true, true, true, true, false, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, false, true, true, false, true, false, true, true, true, true, true, true, true, true, true, true, true, true, false, true, false, true, true, true],
    f := [[], [{ f := { a := 3, cp := 59, j := 0, c := 59, twoK := 4 }, P := 59, k := 1 }], [], [], [], [], [], [], [], [{ f := { a := 7, cp := 59, j := 1, c := 118, twoK := 8 }, P := 59, k := 9 }], [], [], [], [], [{ f := { a := 59, cp := 1, j := 0, c := 1, twoK := 4 }, P := 59, k := 14 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 59, cp := 7, j := 0, c := 7, twoK := 4 }, P := 59, k := 33 }], [], [{ f := { a := 15, cp := 59, j := 0, c := 59, twoK := 4 }, P := 59, k := 35 }], [], [], [{ f := { a := 59, cp := 21, j := 0, c := 21, twoK := 4 }, P := 59, k := 38 }], [], [{ f := { a := 59, cp := 3, j := 0, c := 3, twoK := 4 }, P := 59, k := 40 }], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 295, cp := 1, j := 2, c := 4, twoK := 8 }, P := 59, k := 53 }], [], [{ f := { a := 3, cp := 59, j := 0, c := 59, twoK := 4 }, P := 59, k := 55 }], [], [], []] }

set_option maxRecDepth 400000 in
def rec13_27 : FaceRec :=
  { s := 6001,
    a := [true, true, false, true, true, true, true, false, true, true, false, true, true, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, false, true, true, true, true, true, false, true, false, true, true],
    f := [[], [], [{ f := { a := 59, cp := 1, j := 0, c := 1, twoK := 4 }, P := 59, k := 2 }], [], [], [], [], [{ f := { a := 59, cp := 15, j := 0, c := 15, twoK := 4 }, P := 59, k := 7 }], [], [], [{ f := { a := 11, cp := 59, j := 0, c := 59, twoK := 4 }, P := 59, k := 10 }], [], [], [], [], [], [], [{ f := { a := 231, cp := 59, j := 0, c := 59, twoK := 4 }, P := 59, k := 17 }], [], [], [], [], [], [{ f := { a := 15, cp := 59, j := 2, c := 236, twoK := 8 }, P := 59, k := 23 }], [], [], [], [], [{ f := { a := 59, cp := 3, j := 0, c := 3, twoK := 4 }, P := 59, k := 28 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 59, j := 0, c := 59, twoK := 4 }, P := 59, k := 43 }], [], [], [], [], [{ f := { a := 3, cp := 59, j := 0, c := 59, twoK := 4 }, P := 59, k := 48 }], [], [], [], [], [], [{ f := { a := 59, cp := 5, j := 0, c := 5, twoK := 4 }, P := 59, k := 54 }], [], [{ f := { a := 7, cp := 59, j := 0, c := 59, twoK := 4 }, P := 59, k := 56 }], [], []] }

set_option maxRecDepth 400000 in
def rec13_28 : FaceRec :=
  { s := 6169,
    a := [true, true, true, true, false, true, true, true, true, true, true, true, false, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, false, false, true, true, true, true, true, true, true, true, true, true, true, false, true, false],
    f := [[], [], [], [], [{ f := { a := 3, cp := 59, j := 0, c := 59, twoK := 4 }, P := 59, k := 4 }], [], [], [], [], [], [], [], [{ f := { a := 7, cp := 59, j := 0, c := 59, twoK := 4 }, P := 59, k := 12 }], [], [], [], [], [{ f := { a := 59, cp := 1, j := 0, c := 1, twoK := 4 }, P := 59, k := 17 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 15, cp := 59, j := 0, c := 59, twoK := 4 }, P := 59, k := 38 }], [], [], [], [], [{ f := { a := 59, cp := 3, j := 0, c := 3, twoK := 4 }, P := 59, k := 43 }], [{ f := { a := 35, cp := 59, j := 0, c := 59, twoK := 4 }, P := 59, k := 44 }], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 295, cp := 1, j := 2, c := 4, twoK := 8 }, P := 59, k := 56 }], [], [{ f := { a := 3, cp := 59, j := 0, c := 59, twoK := 4 }, P := 59, k := 58 }]] }

set_option maxRecDepth 400000 in
def rec13_29 : FaceRec :=
  { s := 6241,
    a := [true, true, false, true, true, true, true, true, false, true, false, true, true, true, true, false, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, true, true, false, true, false, true, true, false, true, false, true, true, false, true, true, true, true, true, true, true, true, true, true, true, false, true, true],
    f := [[], [], [{ f := { a := 3, cp := 59, j := 0, c := 59, twoK := 4 }, P := 59, k := 2 }], [], [], [], [], [], [{ f := { a := 59, cp := 5, j := 0, c := 5, twoK := 4 }, P := 59, k := 8 }], [], [{ f := { a := 7, cp := 59, j := 1, c := 118, twoK := 8 }, P := 59, k := 10 }], [], [], [], [], [{ f := { a := 59, cp := 1, j := 0, c := 1, twoK := 4 }, P := 59, k := 15 }], [], [], [], [], [{ f := { a := 59, cp := 15, j := 0, c := 15, twoK := 4 }, P := 59, k := 20 }], [], [], [], [], [], [{ f := { a := 1239, cp := 5, j := 2, c := 20, twoK := 8 }, P := 59, k := 26 }], [], [], [], [], [], [], [], [{ f := { a := 59, cp := 7, j := 0, c := 7, twoK := 4 }, P := 59, k := 34 }], [], [{ f := { a := 15, cp := 59, j := 2, c := 236, twoK := 8 }, P := 59, k := 36 }], [], [], [{ f := { a := 59, cp := 21, j := 0, c := 21, twoK := 4 }, P := 59, k := 39 }], [], [{ f := { a := 59, cp := 3, j := 0, c := 3, twoK := 4 }, P := 59, k := 41 }], [], [], [{ f := { a := 59, cp := 35, j := 0, c := 35, twoK := 4 }, P := 59, k := 44 }], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 59, j := 0, c := 59, twoK := 4 }, P := 59, k := 56 }], [], []] }

set_option maxRecDepth 400000 in
def rec13_30 : FaceRec :=
  { s := 6889,
    a := [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, false, true, false, true, true, true, true, false, true, true, true, true, true, true, true, false, true, true, true, true, false, true, true],
    f := [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 15, cp := 59, j := 0, c := 59, twoK := 4 }, P := 59, k := 18 }], [], [], [], [], [{ f := { a := 59, cp := 3, j := 0, c := 3, twoK := 4 }, P := 59, k := 23 }], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 295, cp := 1, j := 2, c := 4, twoK := 8 }, P := 59, k := 36 }], [], [{ f := { a := 3, cp := 59, j := 0, c := 59, twoK := 4 }, P := 59, k := 38 }], [], [], [], [], [{ f := { a := 3, cp := 59, j := 0, c := 59, twoK := 4 }, P := 59, k := 43 }], [], [], [], [], [], [], [], [{ f := { a := 7, cp := 59, j := 2, c := 236, twoK := 8 }, P := 59, k := 51 }], [], [], [], [], [{ f := { a := 59, cp := 1, j := 0, c := 1, twoK := 4 }, P := 59, k := 56 }], [], []] }

set_option maxRecDepth 400000 in
def rec13_31 : FaceRec :=
  { s := 7561,
    a := [true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, false, true, true, true, true, true, false, true, false, true, true, true, true, false, false],
    f := [[], [], [], [{ f := { a := 59, cp := 15, j := 0, c := 15, twoK := 4 }, P := 59, k := 3 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 15, cp := 59, j := 2, c := 236, twoK := 8 }, P := 59, k := 19 }], [], [], [], [], [{ f := { a := 59, cp := 3, j := 0, c := 3, twoK := 4 }, P := 59, k := 24 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 59, j := 0, c := 59, twoK := 4 }, P := 59, k := 39 }], [], [], [], [], [{ f := { a := 3, cp := 59, j := 0, c := 59, twoK := 4 }, P := 59, k := 44 }], [], [], [], [], [], [{ f := { a := 59, cp := 5, j := 0, c := 5, twoK := 4 }, P := 59, k := 50 }], [], [{ f := { a := 7, cp := 59, j := 2, c := 236, twoK := 8 }, P := 59, k := 52 }], [], [], [], [], [{ f := { a := 59, cp := 1, j := 0, c := 1, twoK := 4 }, P := 59, k := 57 }], [{ f := { a := 1239, cp := 55, j := 1, c := 110, twoK := 8 }, P := 59, k := 58 }]] }

set_option maxRecDepth 400000 in
def rec13_32 : FaceRec :=
  { s := 7681,
    a := [true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, false, true, true, true, true, true, false, true, false, true, true, true, true, false, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true],
    f := [[], [{ f := { a := 59, cp := 3, j := 0, c := 3, twoK := 4 }, P := 59, k := 1 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 59, j := 0, c := 59, twoK := 4 }, P := 59, k := 16 }], [], [], [], [], [{ f := { a := 3, cp := 59, j := 0, c := 59, twoK := 4 }, P := 59, k := 21 }], [], [], [], [], [], [{ f := { a := 59, cp := 5, j := 0, c := 5, twoK := 4 }, P := 59, k := 27 }], [], [{ f := { a := 7, cp := 59, j := 0, c := 59, twoK := 4 }, P := 59, k := 29 }], [], [], [], [], [{ f := { a := 59, cp := 1, j := 0, c := 1, twoK := 4 }, P := 59, k := 34 }], [], [], [], [], [{ f := { a := 59, cp := 15, j := 0, c := 15, twoK := 4 }, P := 59, k := 39 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 15, cp := 59, j := 2, c := 236, twoK := 8 }, P := 59, k := 55 }], [], [], []] }

set_option maxRecDepth 400000 in
def rec13_33 : FaceRec :=
  { s := 7921,
    a := [true, true, true, true, true, true, true, false, true, false, true, true, false, true, false, true, true, false, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, false, true, true, true, true, true, false, true, false, true, true, true, true, false, true, true, true, true, false, true, true, true, true, true, false],
    f := [[], [], [], [], [], [], [], [{ f := { a := 59, cp := 7, j := 0, c := 7, twoK := 4 }, P := 59, k := 7 }], [], [{ f := { a := 15, cp := 59, j := 2, c := 236, twoK := 8 }, P := 59, k := 9 }], [], [], [{ f := { a := 59, cp := 21, j := 0, c := 21, twoK := 4 }, P := 59, k := 12 }], [], [{ f := { a := 59, cp := 3, j := 0, c := 3, twoK := 4 }, P := 59, k := 14 }], [], [], [{ f := { a := 59, cp := 35, j := 0, c := 35, twoK := 4 }, P := 59, k := 17 }], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 59, j := 0, c := 59, twoK := 4 }, P := 59, k := 29 }], [], [], [], [], [{ f := { a := 3, cp := 59, j := 0, c := 59, twoK := 4 }, P := 59, k := 34 }], [], [], [], [], [], [{ f := { a := 59, cp := 5, j := 0, c := 5, twoK := 4 }, P := 59, k := 40 }], [], [{ f := { a := 7, cp := 59, j := 1, c := 118, twoK := 8 }, P := 59, k := 42 }], [], [], [], [], [{ f := { a := 59, cp := 1, j := 0, c := 1, twoK := 4 }, P := 59, k := 47 }], [], [], [], [], [{ f := { a := 59, cp := 15, j := 0, c := 15, twoK := 4 }, P := 59, k := 52 }], [], [], [], [], [], [{ f := { a := 1239, cp := 5, j := 2, c := 20, twoK := 8 }, P := 59, k := 58 }]] }

set_option maxRecDepth 400000 in
def rec13_34 : FaceRec :=
  { s := 8089,
    a := [true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, false, true, true, false, true, false, true, true, true, true, true, true, true, true, true, true, true, true, false, true, false, true, true, true, true, false, true, true, true, true, true, true, true, false, true],
    f := [[], [], [], [{ f := { a := 59, cp := 1, j := 0, c := 1, twoK := 4 }, P := 59, k := 3 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 59, cp := 7, j := 0, c := 7, twoK := 4 }, P := 59, k := 22 }], [], [{ f := { a := 15, cp := 59, j := 0, c := 59, twoK := 4 }, P := 59, k := 24 }], [], [], [{ f := { a := 59, cp := 21, j := 0, c := 21, twoK := 4 }, P := 59, k := 27 }], [], [{ f := { a := 59, cp := 3, j := 0, c := 3, twoK := 4 }, P := 59, k := 29 }], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 295, cp := 1, j := 2, c := 4, twoK := 8 }, P := 59, k := 42 }], [], [{ f := { a := 3, cp := 59, j := 0, c := 59, twoK := 4 }, P := 59, k := 44 }], [], [], [], [], [{ f := { a := 3, cp := 59, j := 0, c := 59, twoK := 4 }, P := 59, k := 49 }], [], [], [], [], [], [], [], [{ f := { a := 7, cp := 59, j := 1, c := 118, twoK := 8 }, P := 59, k := 57 }], []] }

set_option maxRecDepth 400000 in
def rec13_35 : FaceRec :=
  { s := 8761,
    a := [true, true, true, true, false, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, true, true, false, true, false, true, true, false, true, false, true, true, false, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, false, true, true, true, true, true, false, true, false],
    f := [[], [], [], [], [{ f := { a := 59, cp := 1, j := 0, c := 1, twoK := 4 }, P := 59, k := 4 }], [], [], [], [], [{ f := { a := 59, cp := 15, j := 0, c := 15, twoK := 4 }, P := 59, k := 9 }], [], [], [], [], [], [{ f := { a := 1239, cp := 5, j := 2, c := 20, twoK := 8 }, P := 59, k := 15 }], [], [], [], [], [], [], [], [{ f := { a := 59, cp := 7, j := 0, c := 7, twoK := 4 }, P := 59, k := 23 }], [], [{ f := { a := 15, cp := 59, j := 2, c := 236, twoK := 8 }, P := 59, k := 25 }], [], [], [{ f := { a := 59, cp := 21, j := 0, c := 21, twoK := 4 }, P := 59, k := 28 }], [], [{ f := { a := 59, cp := 3, j := 0, c := 3, twoK := 4 }, P := 59, k := 30 }], [], [], [{ f := { a := 59, cp := 35, j := 0, c := 35, twoK := 4 }, P := 59, k := 33 }], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 59, j := 0, c := 59, twoK := 4 }, P := 59, k := 45 }], [], [], [], [], [{ f := { a := 3, cp := 59, j := 0, c := 59, twoK := 4 }, P := 59, k := 50 }], [], [], [], [], [], [{ f := { a := 59, cp := 5, j := 0, c := 5, twoK := 4 }, P := 59, k := 56 }], [], [{ f := { a := 7, cp := 59, j := 1, c := 118, twoK := 8 }, P := 59, k := 58 }]] }

/-- The thirty six records of the prime 59. -/
def data13 : List FaceRec :=
  [rec13_0, rec13_1, rec13_2, rec13_3, rec13_4, rec13_5, rec13_6, rec13_7, rec13_8, rec13_9, rec13_10, rec13_11, rec13_12, rec13_13, rec13_14, rec13_15, rec13_16, rec13_17, rec13_18, rec13_19, rec13_20, rec13_21, rec13_22, rec13_23, rec13_24, rec13_25, rec13_26, rec13_27, rec13_28, rec13_29, rec13_30, rec13_31, rec13_32, rec13_33, rec13_34, rec13_35]

/-- The modulus of stage 13: 9240 * 832363787945546597. -/
def M13 : Nat := 9240 * 832363787945546597

-- Every base class has a record.
set_option maxRecDepth 400000 in
theorem data13_classes : ∀ s ∈ residualClasses, ∃ e ∈ data13, e.s = s := by
  decide

-- Every residue that is not allowed stores a progression with period 59 and
-- offset the residue.
set_option maxRecDepth 400000 in
theorem data13_cells : ∀ e ∈ data13, ∀ t < 59, e.a.getD t false = false →
    ∃ g, g ∈ e.f.getD t ([] : List Nine.Stage4Data.Prog4) ∧ g.P = 59 ∧ g.k = t := by
  decide

-- The facts of every stored face progression.
set_option maxRecDepth 400000 in
theorem data13_facts : ∀ e ∈ data13, ∀ c ∈ e.f, ∀ g ∈ c, FaceFacts 59 e.s g := by
  decide

-- The tables hold 1795 allowed residues and the records store 329
-- face progressions.
set_option maxRecDepth 400000 in
theorem counts13 :
    (data13.flatMap (fun e => e.a)).count true = 1795 ∧
      (data13.flatMap (fun e => e.f.flatMap id)).length = 329 := by
  decide

/-- An integer is undecided after stage 13 when it is undecided after stage
    12 and the residue of its index modulo 59 is allowed. -/
def Residual13 (n : Nat) : Prop :=
  Residual12 n ∧ InFaceTables data13 59 M13 n = true

/-- The cover of stage 13. -/
theorem reduce13 (n : Nat) (hn : 2 ≤ n) (h : ¬ Residual13 n) : Solvable n :=
  face_stage Residual12 reduce12 59 832363787945546597 M13 (by decide) (by decide) (by decide) (by decide)
    data13 data13_classes data13_cells data13_facts n hn h

/-- A least counterexample is undecided after stage 13. -/
theorem least13 (n : Nat) (hn : 2 ≤ n) (h : ¬ Solvable n) (_hmin : ∀ m, 2 ≤ m → m < n → Solvable m) :
    Residual13 n :=
  Classical.byContradiction (fun hc => h (reduce13 n hn hc))

#print axioms data13_classes
#print axioms data13_cells
#print axioms data13_facts
#print axioms counts13
#print axioms reduce13
#print axioms least13

end Nine.Stage13
