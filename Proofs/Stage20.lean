import Proofs.Stage19

/- Stage 20: the prime 89 by faces (Proofs/Faces.lean).

   The records store 209 face progressions and the tables hold 2995
   allowed residues modulo 89. An integer is undecided after stage 20 when it
   is undecided after stage 19 and the residue of its index modulo 89 is
   allowed for its base class. Every integer at least two that is not undecided
   after stage 20 is solvable, and a least counterexample is undecided after
   stage 20. Every statement is unconditional. -/
namespace Nine.Stage20
open Nine.Fractions Nine.Straus Nine.Cover Nine.Faces Nine.Stage4Data Nine.Stage19

-- The thirty six records of the prime 89.
set_option maxRecDepth 400000 in
def rec20_0 : FaceRec :=
  { s := 1,
    a := [true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, false, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true],
    f := [[], [{ f := { a := 15, cp := 89, j := 2, c := 356, twoK := 8 }, P := 89, k := 1 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 89, j := 0, c := 89, twoK := 4 }, P := 89, k := 39 }], [], [], [{ f := { a := 623, cp := 3, j := 2, c := 12, twoK := 8 }, P := 89, k := 42 }], [], [], [{ f := { a := 7, cp := 89, j := 0, c := 89, twoK := 4 }, P := 89, k := 45 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 89, j := 0, c := 89, twoK := 4 }, P := 89, k := 67 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec20_1 : FaceRec :=
  { s := 169,
    a := [true, true, true, true, true, false, true, true, false, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true],
    f := [[], [], [], [], [], [{ f := { a := 3, cp := 89, j := 0, c := 89, twoK := 4 }, P := 89, k := 5 }], [], [], [{ f := { a := 623, cp := 3, j := 2, c := 12, twoK := 8 }, P := 89, k := 8 }], [], [], [{ f := { a := 7, cp := 89, j := 0, c := 89, twoK := 4 }, P := 89, k := 11 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 89, j := 0, c := 89, twoK := 4 }, P := 89, k := 33 }], [], [{ f := { a := 35, cp := 89, j := 0, c := 89, twoK := 4 }, P := 89, k := 35 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 15, cp := 89, j := 0, c := 89, twoK := 4 }, P := 89, k := 56 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 623, cp := 33, j := 0, c := 33, twoK := 4 }, P := 89, k := 80 }], [], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec20_2 : FaceRec :=
  { s := 289,
    a := [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, false, true, true, true],
    f := [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 1335, cp := 7, j := 1, c := 14, twoK := 8 }, P := 89, k := 16 }], [], [], [{ f := { a := 15, cp := 89, j := 0, c := 89, twoK := 4 }, P := 89, k := 19 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 89, j := 0, c := 89, twoK := 4 }, P := 89, k := 57 }], [], [], [], [], [], [{ f := { a := 7, cp := 89, j := 1, c := 178, twoK := 8 }, P := 89, k := 63 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 623, cp := 3, j := 0, c := 3, twoK := 4 }, P := 89, k := 80 }], [], [], [], [], [{ f := { a := 3, cp := 89, j := 0, c := 89, twoK := 4 }, P := 89, k := 85 }], [], [], []] }

set_option maxRecDepth 400000 in
def rec20_3 : FaceRec :=
  { s := 361,
    a := [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true],
    f := [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 89, j := 0, c := 89, twoK := 4 }, P := 89, k := 17 }], [], [], [], [], [], [{ f := { a := 7, cp := 89, j := 2, c := 356, twoK := 8 }, P := 89, k := 23 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 89, j := 0, c := 89, twoK := 4 }, P := 89, k := 45 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 623, cp := 3, j := 1, c := 6, twoK := 8 }, P := 89, k := 63 }], [], [], [], [], [{ f := { a := 15, cp := 89, j := 2, c := 356, twoK := 8 }, P := 89, k := 68 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec20_4 : FaceRec :=
  { s := 529,
    a := [true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true],
    f := [[], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 89, j := 0, c := 89, twoK := 4 }, P := 89, k := 11 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 623, cp := 3, j := 1, c := 6, twoK := 8 }, P := 89, k := 29 }], [], [], [], [], [{ f := { a := 15, cp := 89, j := 0, c := 89, twoK := 4 }, P := 89, k := 34 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 89, j := 0, c := 89, twoK := 4 }, P := 89, k := 72 }], [], [], [], [], [], [{ f := { a := 7, cp := 89, j := 2, c := 356, twoK := 8 }, P := 89, k := 78 }], [], [], [], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec20_5 : FaceRec :=
  { s := 841,
    a := [true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, false, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true],
    f := [[], [], [], [], [], [], [], [], [], [{ f := { a := 15, cp := 89, j := 2, c := 356, twoK := 8 }, P := 89, k := 9 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 89, j := 0, c := 89, twoK := 4 }, P := 89, k := 47 }], [], [], [{ f := { a := 623, cp := 3, j := 2, c := 12, twoK := 8 }, P := 89, k := 50 }], [], [], [{ f := { a := 7, cp := 89, j := 0, c := 89, twoK := 4 }, P := 89, k := 53 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 979, cp := 7, j := 0, c := 7, twoK := 4 }, P := 89, k := 71 }], [], [], [], [{ f := { a := 3, cp := 89, j := 0, c := 89, twoK := 4 }, P := 89, k := 75 }], [], [], [], [], [], [], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec20_6 : FaceRec :=
  { s := 961,
    a := [true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true],
    f := [[], [], [], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 89, j := 0, c := 89, twoK := 4 }, P := 89, k := 10 }], [], [], [], [], [], [{ f := { a := 7, cp := 89, j := 1, c := 178, twoK := 8 }, P := 89, k := 16 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 623, cp := 3, j := 0, c := 3, twoK := 4 }, P := 89, k := 33 }], [], [], [], [], [{ f := { a := 3, cp := 89, j := 0, c := 89, twoK := 4 }, P := 89, k := 38 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 15, cp := 89, j := 2, c := 356, twoK := 8 }, P := 89, k := 61 }], [], [], [], [], [], [], [], [], [], [{ f := { a := 623, cp := 33, j := 1, c := 66, twoK := 8 }, P := 89, k := 71 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec20_7 : FaceRec :=
  { s := 1201,
    a := [true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true],
    f := [[], [], [], [], [{ f := { a := 979, cp := 5, j := 0, c := 5, twoK := 4 }, P := 89, k := 4 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 89, j := 0, c := 89, twoK := 4 }, P := 89, k := 25 }], [], [], [], [], [], [{ f := { a := 7, cp := 89, j := 2, c := 356, twoK := 8 }, P := 89, k := 31 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 89, j := 0, c := 89, twoK := 4 }, P := 89, k := 53 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 623, cp := 3, j := 1, c := 6, twoK := 8 }, P := 89, k := 71 }], [], [], [], [], [{ f := { a := 15, cp := 89, j := 2, c := 356, twoK := 8 }, P := 89, k := 76 }], [], [], [], [], [], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec20_8 : FaceRec :=
  { s := 1369,
    a := [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, false, true, true],
    f := [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 89, j := 0, c := 89, twoK := 4 }, P := 89, k := 19 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 623, cp := 3, j := 1, c := 6, twoK := 8 }, P := 89, k := 37 }], [], [], [], [], [{ f := { a := 15, cp := 89, j := 0, c := 89, twoK := 4 }, P := 89, k := 42 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 89, j := 0, c := 89, twoK := 4 }, P := 89, k := 80 }], [], [], [], [], [], [{ f := { a := 7, cp := 89, j := 2, c := 356, twoK := 8 }, P := 89, k := 86 }], [], []] }

set_option maxRecDepth 400000 in
def rec20_9 : FaceRec :=
  { s := 1681,
    a := [true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, false, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true],
    f := [[], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 4895, cp := 3, j := 1, c := 6, twoK := 8 }, P := 89, k := 12 }], [], [], [], [], [{ f := { a := 15, cp := 89, j := 2, c := 356, twoK := 8 }, P := 89, k := 17 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 89, j := 0, c := 89, twoK := 4 }, P := 89, k := 55 }], [], [], [{ f := { a := 623, cp := 3, j := 2, c := 12, twoK := 8 }, P := 89, k := 58 }], [], [], [{ f := { a := 7, cp := 89, j := 0, c := 89, twoK := 4 }, P := 89, k := 61 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 89, j := 0, c := 89, twoK := 4 }, P := 89, k := 83 }], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec20_10 : FaceRec :=
  { s := 1849,
    a := [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, false, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true],
    f := [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 89, j := 0, c := 89, twoK := 4 }, P := 89, k := 21 }], [], [], [{ f := { a := 623, cp := 3, j := 2, c := 12, twoK := 8 }, P := 89, k := 24 }], [], [], [{ f := { a := 7, cp := 89, j := 0, c := 89, twoK := 4 }, P := 89, k := 27 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 89, j := 0, c := 89, twoK := 4 }, P := 89, k := 49 }], [], [{ f := { a := 35, cp := 89, j := 0, c := 89, twoK := 4 }, P := 89, k := 51 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 15, cp := 89, j := 0, c := 89, twoK := 4 }, P := 89, k := 72 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec20_11 : FaceRec :=
  { s := 2041,
    a := [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, false, true, true, false, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, false, true, true, true, true],
    f := [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 89, j := 0, c := 89, twoK := 4 }, P := 89, k := 33 }], [], [], [], [], [], [{ f := { a := 7, cp := 89, j := 2, c := 356, twoK := 8 }, P := 89, k := 39 }], [], [], [{ f := { a := 55, cp := 89, j := 2, c := 356, twoK := 8 }, P := 89, k := 42 }], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 231, cp := 89, j := 2, c := 356, twoK := 8 }, P := 89, k := 53 }], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 89, j := 0, c := 89, twoK := 4 }, P := 89, k := 61 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 623, cp := 3, j := 1, c := 6, twoK := 8 }, P := 89, k := 79 }], [], [], [], [], [{ f := { a := 15, cp := 89, j := 2, c := 356, twoK := 8 }, P := 89, k := 84 }], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec20_12 : FaceRec :=
  { s := 2209,
    a := [true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false],
    f := [[], [], [], [], [], [{ f := { a := 7, cp := 89, j := 2, c := 356, twoK := 8 }, P := 89, k := 5 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 89, j := 0, c := 89, twoK := 4 }, P := 89, k := 27 }], [], [{ f := { a := 35, cp := 979, j := 0, c := 979, twoK := 4 }, P := 89, k := 29 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 623, cp := 3, j := 1, c := 6, twoK := 8 }, P := 89, k := 45 }], [], [], [], [], [{ f := { a := 15, cp := 89, j := 0, c := 89, twoK := 4 }, P := 89, k := 50 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 89, j := 0, c := 89, twoK := 4 }, P := 89, k := 88 }]] }

set_option maxRecDepth 400000 in
def rec20_13 : FaceRec :=
  { s := 2521,
    a := [true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, false, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true],
    f := [[], [], [{ f := { a := 3, cp := 89, j := 0, c := 89, twoK := 4 }, P := 89, k := 2 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 15, cp := 89, j := 2, c := 356, twoK := 8 }, P := 89, k := 25 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 979, cp := 5, j := 0, c := 5, twoK := 4 }, P := 89, k := 42 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 89, j := 0, c := 89, twoK := 4 }, P := 89, k := 63 }], [], [], [{ f := { a := 623, cp := 3, j := 2, c := 12, twoK := 8 }, P := 89, k := 66 }], [], [], [{ f := { a := 7, cp := 89, j := 0, c := 89, twoK := 4 }, P := 89, k := 69 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec20_14 : FaceRec :=
  { s := 2641,
    a := [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true],
    f := [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 89, j := 0, c := 89, twoK := 4 }, P := 89, k := 26 }], [], [], [], [], [], [{ f := { a := 7, cp := 89, j := 1, c := 178, twoK := 8 }, P := 89, k := 32 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 623, cp := 3, j := 0, c := 3, twoK := 4 }, P := 89, k := 49 }], [], [], [], [], [{ f := { a := 3, cp := 89, j := 0, c := 89, twoK := 4 }, P := 89, k := 54 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 15, cp := 89, j := 2, c := 356, twoK := 8 }, P := 89, k := 77 }], [], [], [], [], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec20_15 : FaceRec :=
  { s := 2689,
    a := [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, false, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, false, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true],
    f := [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 89, j := 0, c := 89, twoK := 4 }, P := 89, k := 29 }], [], [], [{ f := { a := 623, cp := 3, j := 2, c := 12, twoK := 8 }, P := 89, k := 32 }], [], [], [{ f := { a := 7, cp := 89, j := 0, c := 89, twoK := 4 }, P := 89, k := 35 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 979, cp := 7, j := 0, c := 7, twoK := 4 }, P := 89, k := 53 }], [], [], [], [{ f := { a := 3, cp := 89, j := 0, c := 89, twoK := 4 }, P := 89, k := 57 }], [], [{ f := { a := 35, cp := 89, j := 0, c := 89, twoK := 4 }, P := 89, k := 59 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 15, cp := 89, j := 0, c := 89, twoK := 4 }, P := 89, k := 80 }], [], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec20_16 : FaceRec :=
  { s := 2809,
    a := [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, false, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, false, true],
    f := [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 623, cp := 3, j := 0, c := 3, twoK := 4 }, P := 89, k := 15 }], [], [], [], [], [{ f := { a := 3, cp := 89, j := 0, c := 89, twoK := 4 }, P := 89, k := 20 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 1335, cp := 7, j := 1, c := 14, twoK := 8 }, P := 89, k := 40 }], [], [], [{ f := { a := 15, cp := 89, j := 0, c := 89, twoK := 4 }, P := 89, k := 43 }], [], [], [], [], [], [], [], [], [], [{ f := { a := 623, cp := 33, j := 1, c := 66, twoK := 8 }, P := 89, k := 53 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 89, j := 0, c := 89, twoK := 4 }, P := 89, k := 81 }], [], [], [], [], [], [{ f := { a := 7, cp := 89, j := 1, c := 178, twoK := 8 }, P := 89, k := 87 }], []] }

set_option maxRecDepth 400000 in
def rec20_17 : FaceRec :=
  { s := 3361,
    a := [true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, false, true, true, false, true, true, false, true, true, true, true, true, true, true, true],
    f := [[], [], [], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 89, j := 0, c := 89, twoK := 4 }, P := 89, k := 10 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 15, cp := 89, j := 2, c := 356, twoK := 8 }, P := 89, k := 33 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 89, j := 0, c := 89, twoK := 4 }, P := 89, k := 71 }], [], [], [{ f := { a := 623, cp := 3, j := 2, c := 12, twoK := 8 }, P := 89, k := 74 }], [], [], [{ f := { a := 7, cp := 89, j := 0, c := 89, twoK := 4 }, P := 89, k := 77 }], [], [], [{ f := { a := 55, cp := 89, j := 2, c := 356, twoK := 8 }, P := 89, k := 80 }], [], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec20_18 : FaceRec :=
  { s := 3481,
    a := [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true],
    f := [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 89, j := 0, c := 89, twoK := 4 }, P := 89, k := 34 }], [], [], [], [], [], [{ f := { a := 7, cp := 89, j := 1, c := 178, twoK := 8 }, P := 89, k := 40 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 623, cp := 3, j := 0, c := 3, twoK := 4 }, P := 89, k := 57 }], [], [], [], [], [{ f := { a := 3, cp := 89, j := 0, c := 89, twoK := 4 }, P := 89, k := 62 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 15, cp := 89, j := 2, c := 356, twoK := 8 }, P := 89, k := 85 }], [], [], []] }

set_option maxRecDepth 400000 in
def rec20_19 : FaceRec :=
  { s := 3529,
    a := [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, false, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false],
    f := [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 89, j := 0, c := 89, twoK := 4 }, P := 89, k := 37 }], [], [], [{ f := { a := 623, cp := 3, j := 2, c := 12, twoK := 8 }, P := 89, k := 40 }], [], [], [{ f := { a := 7, cp := 89, j := 0, c := 89, twoK := 4 }, P := 89, k := 43 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 89, j := 0, c := 89, twoK := 4 }, P := 89, k := 65 }], [], [{ f := { a := 35, cp := 89, j := 0, c := 89, twoK := 4 }, P := 89, k := 67 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 15, cp := 89, j := 0, c := 89, twoK := 4 }, P := 89, k := 88 }]] }

set_option maxRecDepth 400000 in
def rec20_20 : FaceRec :=
  { s := 3721,
    a := [true, true, true, true, true, true, false, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true],
    f := [[], [], [], [], [], [], [{ f := { a := 623, cp := 3, j := 1, c := 6, twoK := 8 }, P := 89, k := 6 }], [], [], [], [], [{ f := { a := 15, cp := 89, j := 2, c := 356, twoK := 8 }, P := 89, k := 11 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 89, j := 0, c := 89, twoK := 4 }, P := 89, k := 49 }], [], [], [], [], [], [{ f := { a := 7, cp := 89, j := 2, c := 356, twoK := 8 }, P := 89, k := 55 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 89, j := 0, c := 89, twoK := 4 }, P := 89, k := 77 }], [], [], [], [], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec20_21 : FaceRec :=
  { s := 4321,
    a := [true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false],
    f := [[], [], [], [], [{ f := { a := 15, cp := 89, j := 2, c := 356, twoK := 8 }, P := 89, k := 4 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 89, j := 0, c := 89, twoK := 4 }, P := 89, k := 42 }], [], [], [], [], [], [{ f := { a := 7, cp := 89, j := 1, c := 178, twoK := 8 }, P := 89, k := 48 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 623, cp := 3, j := 0, c := 3, twoK := 4 }, P := 89, k := 65 }], [], [], [], [], [{ f := { a := 3, cp := 89, j := 0, c := 89, twoK := 4 }, P := 89, k := 70 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 4895, cp := 3, j := 1, c := 6, twoK := 8 }, P := 89, k := 88 }]] }

set_option maxRecDepth 400000 in
def rec20_22 : FaceRec :=
  { s := 4489,
    a := [true, true, true, true, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true],
    f := [[], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 89, j := 0, c := 89, twoK := 4 }, P := 89, k := 8 }], [], [], [], [], [], [{ f := { a := 7, cp := 89, j := 1, c := 178, twoK := 8 }, P := 89, k := 14 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 623, cp := 3, j := 0, c := 3, twoK := 4 }, P := 89, k := 31 }], [], [], [], [], [{ f := { a := 3, cp := 89, j := 0, c := 89, twoK := 4 }, P := 89, k := 36 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 1335, cp := 7, j := 1, c := 14, twoK := 8 }, P := 89, k := 56 }], [], [], [{ f := { a := 15, cp := 89, j := 0, c := 89, twoK := 4 }, P := 89, k := 59 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec20_23 : FaceRec :=
  { s := 5041,
    a := [true, false, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true],
    f := [[], [{ f := { a := 623, cp := 3, j := 2, c := 12, twoK := 8 }, P := 89, k := 1 }], [], [], [{ f := { a := 7, cp := 89, j := 0, c := 89, twoK := 4 }, P := 89, k := 4 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 89, j := 0, c := 89, twoK := 4 }, P := 89, k := 26 }], [], [], [{ f := { a := 979, cp := 35, j := 0, c := 35, twoK := 4 }, P := 89, k := 29 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 15, cp := 89, j := 2, c := 356, twoK := 8 }, P := 89, k := 49 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 89, j := 0, c := 89, twoK := 4 }, P := 89, k := 87 }], []] }

set_option maxRecDepth 400000 in
def rec20_24 : FaceRec :=
  { s := 5161,
    a := [true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true],
    f := [[], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 15, cp := 89, j := 2, c := 356, twoK := 8 }, P := 89, k := 12 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 979, cp := 5, j := 0, c := 5, twoK := 4 }, P := 89, k := 29 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 89, j := 0, c := 89, twoK := 4 }, P := 89, k := 50 }], [], [], [], [], [], [{ f := { a := 7, cp := 89, j := 1, c := 178, twoK := 8 }, P := 89, k := 56 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 623, cp := 3, j := 0, c := 3, twoK := 4 }, P := 89, k := 73 }], [], [], [], [], [{ f := { a := 3, cp := 89, j := 0, c := 89, twoK := 4 }, P := 89, k := 78 }], [], [], [], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec20_25 : FaceRec :=
  { s := 5329,
    a := [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true],
    f := [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 89, j := 0, c := 89, twoK := 4 }, P := 89, k := 16 }], [], [], [], [], [], [{ f := { a := 7, cp := 89, j := 1, c := 178, twoK := 8 }, P := 89, k := 22 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 623, cp := 3, j := 0, c := 3, twoK := 4 }, P := 89, k := 39 }], [], [], [], [], [{ f := { a := 3, cp := 89, j := 0, c := 89, twoK := 4 }, P := 89, k := 44 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 1335, cp := 7, j := 1, c := 14, twoK := 8 }, P := 89, k := 64 }], [], [], [{ f := { a := 15, cp := 89, j := 0, c := 89, twoK := 4 }, P := 89, k := 67 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec20_26 : FaceRec :=
  { s := 5569,
    a := [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, false, true, true, true, true, true, true],
    f := [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 89, j := 0, c := 89, twoK := 4 }, P := 89, k := 31 }], [], [], [], [], [], [{ f := { a := 7, cp := 89, j := 2, c := 356, twoK := 8 }, P := 89, k := 37 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 89, j := 0, c := 89, twoK := 4 }, P := 89, k := 59 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 623, cp := 3, j := 1, c := 6, twoK := 8 }, P := 89, k := 77 }], [], [], [], [], [{ f := { a := 15, cp := 89, j := 0, c := 89, twoK := 4 }, P := 89, k := 82 }], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec20_27 : FaceRec :=
  { s := 6001,
    a := [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, false, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, false, true, true],
    f := [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 15, cp := 89, j := 2, c := 356, twoK := 8 }, P := 89, k := 20 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 89, j := 0, c := 89, twoK := 4 }, P := 89, k := 58 }], [], [], [], [], [], [{ f := { a := 7, cp := 89, j := 1, c := 178, twoK := 8 }, P := 89, k := 64 }], [], [], [{ f := { a := 55, cp := 89, j := 2, c := 356, twoK := 8 }, P := 89, k := 67 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 623, cp := 3, j := 0, c := 3, twoK := 4 }, P := 89, k := 81 }], [], [], [], [], [{ f := { a := 3, cp := 89, j := 0, c := 89, twoK := 4 }, P := 89, k := 86 }], [], []] }

set_option maxRecDepth 400000 in
def rec20_28 : FaceRec :=
  { s := 6169,
    a := [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true],
    f := [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 89, j := 0, c := 89, twoK := 4 }, P := 89, k := 24 }], [], [], [], [], [], [{ f := { a := 7, cp := 89, j := 1, c := 178, twoK := 8 }, P := 89, k := 30 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 623, cp := 3, j := 0, c := 3, twoK := 4 }, P := 89, k := 47 }], [], [], [], [], [{ f := { a := 3, cp := 89, j := 0, c := 89, twoK := 4 }, P := 89, k := 52 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 1335, cp := 7, j := 1, c := 14, twoK := 8 }, P := 89, k := 72 }], [], [], [{ f := { a := 15, cp := 89, j := 0, c := 89, twoK := 4 }, P := 89, k := 75 }], [], [], [], [], [], [], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec20_29 : FaceRec :=
  { s := 6241,
    a := [true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true],
    f := [[], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 89, j := 0, c := 89, twoK := 4 }, P := 89, k := 12 }], [], [], [], [], [{ f := { a := 623, cp := 33, j := 2, c := 132, twoK := 8 }, P := 89, k := 17 }], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 623, cp := 3, j := 1, c := 6, twoK := 8 }, P := 89, k := 30 }], [], [], [], [], [{ f := { a := 15, cp := 89, j := 2, c := 356, twoK := 8 }, P := 89, k := 35 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 89, j := 0, c := 89, twoK := 4 }, P := 89, k := 73 }], [], [], [], [], [], [{ f := { a := 7, cp := 89, j := 2, c := 356, twoK := 8 }, P := 89, k := 79 }], [], [], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec20_30 : FaceRec :=
  { s := 6889,
    a := [true, true, true, true, true, true, true, true, false, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, false, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true],
    f := [[], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 89, j := 0, c := 89, twoK := 4 }, P := 89, k := 8 }], [], [{ f := { a := 35, cp := 89, j := 0, c := 89, twoK := 4 }, P := 89, k := 10 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 15, cp := 89, j := 0, c := 89, twoK := 4 }, P := 89, k := 31 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 89, j := 0, c := 89, twoK := 4 }, P := 89, k := 69 }], [], [], [{ f := { a := 623, cp := 3, j := 2, c := 12, twoK := 8 }, P := 89, k := 72 }], [], [], [{ f := { a := 7, cp := 89, j := 0, c := 89, twoK := 4 }, P := 89, k := 75 }], [], [], [], [], [], [], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec20_31 : FaceRec :=
  { s := 7561,
    a := [true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, false, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true],
    f := [[], [], [], [], [], [], [], [], [{ f := { a := 623, cp := 33, j := 0, c := 33, twoK := 4 }, P := 89, k := 8 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 89, j := 0, c := 89, twoK := 4 }, P := 89, k := 22 }], [], [], [{ f := { a := 623, cp := 3, j := 2, c := 12, twoK := 8 }, P := 89, k := 25 }], [], [], [{ f := { a := 7, cp := 89, j := 0, c := 89, twoK := 4 }, P := 89, k := 28 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 89, j := 0, c := 89, twoK := 4 }, P := 89, k := 50 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 15, cp := 89, j := 2, c := 356, twoK := 8 }, P := 89, k := 73 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec20_32 : FaceRec :=
  { s := 7681,
    a := [true, true, true, true, true, true, true, true, false, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, true, true, true],
    f := [[], [], [], [], [], [], [], [], [{ f := { a := 623, cp := 3, j := 0, c := 3, twoK := 4 }, P := 89, k := 8 }], [], [], [], [], [{ f := { a := 3, cp := 89, j := 0, c := 89, twoK := 4 }, P := 89, k := 13 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 15, cp := 89, j := 2, c := 356, twoK := 8 }, P := 89, k := 36 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 89, j := 0, c := 89, twoK := 4 }, P := 89, k := 74 }], [], [], [], [], [], [{ f := { a := 7, cp := 89, j := 1, c := 178, twoK := 8 }, P := 89, k := 80 }], [], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec20_33 : FaceRec :=
  { s := 7921,
    a := [false, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true],
    f := [[{ f := { a := 3, cp := 89, j := 0, c := 89, twoK := 4 }, P := 89, k := 0 }], [], [], [], [], [], [{ f := { a := 7, cp := 89, j := 2, c := 356, twoK := 8 }, P := 89, k := 6 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 89, j := 0, c := 89, twoK := 4 }, P := 89, k := 28 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 623, cp := 3, j := 1, c := 6, twoK := 8 }, P := 89, k := 46 }], [], [], [], [], [{ f := { a := 15, cp := 89, j := 2, c := 356, twoK := 8 }, P := 89, k := 51 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec20_34 : FaceRec :=
  { s := 8089,
    a := [true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, false],
    f := [[], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 623, cp := 3, j := 1, c := 6, twoK := 8 }, P := 89, k := 12 }], [], [], [], [], [{ f := { a := 15, cp := 89, j := 0, c := 89, twoK := 4 }, P := 89, k := 17 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 89, j := 0, c := 89, twoK := 4 }, P := 89, k := 55 }], [], [], [], [], [], [{ f := { a := 7, cp := 89, j := 2, c := 356, twoK := 8 }, P := 89, k := 61 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 89, j := 0, c := 89, twoK := 4 }, P := 89, k := 83 }], [], [], [], [], [{ f := { a := 623, cp := 33, j := 2, c := 132, twoK := 8 }, P := 89, k := 88 }]] }

set_option maxRecDepth 400000 in
def rec20_35 : FaceRec :=
  { s := 8761,
    a := [true, true, true, true, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true],
    f := [[], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 89, j := 0, c := 89, twoK := 4 }, P := 89, k := 8 }], [], [], [], [], [], [{ f := { a := 7, cp := 89, j := 2, c := 356, twoK := 8 }, P := 89, k := 14 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 89, j := 0, c := 89, twoK := 4 }, P := 89, k := 36 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 623, cp := 3, j := 1, c := 6, twoK := 8 }, P := 89, k := 54 }], [], [], [], [], [{ f := { a := 15, cp := 89, j := 2, c := 356, twoK := 8 }, P := 89, k := 59 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []] }

/-- The thirty six records of the prime 89. -/
def data20 : List FaceRec :=
  [rec20_0, rec20_1, rec20_2, rec20_3, rec20_4, rec20_5, rec20_6, rec20_7, rec20_8, rec20_9, rec20_10, rec20_11, rec20_12, rec20_13, rec20_14, rec20_15, rec20_16, rec20_17, rec20_18, rec20_19, rec20_20, rec20_21, rec20_22, rec20_23, rec20_24, rec20_25, rec20_26, rec20_27, rec20_28, rec20_29, rec20_30, rec20_31, rec20_32, rec20_33, rec20_34, rec20_35]

/-- The modulus of stage 20: 9240 * 10289498656426645355259972987601. -/
def M20 : Nat := 9240 * 10289498656426645355259972987601

-- Every base class has a record.
set_option maxRecDepth 400000 in
theorem data20_classes : ∀ s ∈ residualClasses, ∃ e ∈ data20, e.s = s := by
  decide

-- Every residue that is not allowed stores a progression with period 89 and
-- offset the residue.
set_option maxRecDepth 400000 in
theorem data20_cells : ∀ e ∈ data20, ∀ t < 89, e.a.getD t false = false →
    ∃ g, g ∈ e.f.getD t ([] : List Nine.Stage4Data.Prog4) ∧ g.P = 89 ∧ g.k = t := by
  decide

-- The facts of every stored face progression.
set_option maxRecDepth 400000 in
theorem data20_facts : ∀ e ∈ data20, ∀ c ∈ e.f, ∀ g ∈ c, FaceFacts 89 e.s g := by
  decide

-- The tables hold 2995 allowed residues and the records store 209
-- face progressions.
set_option maxRecDepth 400000 in
theorem counts20 :
    (data20.flatMap (fun e => e.a)).count true = 2995 ∧
      (data20.flatMap (fun e => e.f.flatMap id)).length = 209 := by
  decide

/-- An integer is undecided after stage 20 when it is undecided after stage
    19 and the residue of its index modulo 89 is allowed. -/
def Residual20 (n : Nat) : Prop :=
  Residual19 n ∧ InFaceTables data20 89 M20 n = true

/-- The cover of stage 20. -/
theorem reduce20 (n : Nat) (hn : 2 ≤ n) (h : ¬ Residual20 n) : Solvable n :=
  face_stage Residual19 reduce19 89 10289498656426645355259972987601 M20 (by decide) (by decide) (by decide) (by decide)
    data20 data20_classes data20_cells data20_facts n hn h

/-- A least counterexample is undecided after stage 20. -/
theorem least20 (n : Nat) (hn : 2 ≤ n) (h : ¬ Solvable n) (_hmin : ∀ m, 2 ≤ m → m < n → Solvable m) :
    Residual20 n :=
  Classical.byContradiction (fun hc => h (reduce20 n hn hc))

#print axioms data20_classes
#print axioms data20_cells
#print axioms data20_facts
#print axioms counts20
#print axioms reduce20
#print axioms least20

end Nine.Stage20
