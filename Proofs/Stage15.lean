import Proofs.Stage14

/- Stage 15: the prime 67 by faces (Proofs/Faces.lean).

   The records store 164 face progressions and the tables hold 2248
   allowed residues modulo 67. An integer is undecided after stage 15 when it
   is undecided after stage 14 and the residue of its index modulo 67 is
   allowed for its base class. Every integer at least two that is not undecided
   after stage 15 is solvable, and a least counterexample is undecided after
   stage 15. Every statement is unconditional. -/
namespace Nine.Stage15
open Nine.Fractions Nine.Straus Nine.Cover Nine.Faces Nine.Stage4Data Nine.Stage14

-- The thirty six records of the prime 67.
set_option maxRecDepth 400000 in
def rec15_0 : FaceRec :=
  { s := 1,
    a := [true, true, true, false, true, true, false, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, false, true, true, true, true, true, true],
    f := [[], [], [], [{ f := { a := 335, cp := 21, j := 0, c := 21, twoK := 4 }, P := 67, k := 3 }], [], [], [{ f := { a := 35, cp := 201, j := 0, c := 201, twoK := 4 }, P := 67, k := 6 }], [], [], [], [], [], [{ f := { a := 67, cp := 1, j := 0, c := 1, twoK := 4 }, P := 67, k := 12 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 35, cp := 201, j := 0, c := 201, twoK := 4 }, P := 67, k := 56 }], [], [], [], [{ f := { a := 335, cp := 3, j := 1, c := 6, twoK := 8 }, P := 67, k := 60 }], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec15_1 : FaceRec :=
  { s := 169,
    a := [true, true, true, true, false, true, false, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, false, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true],
    f := [[], [], [], [], [{ f := { a := 335, cp := 7, j := 1, c := 14, twoK := 8 }, P := 67, k := 4 }], [], [{ f := { a := 335, cp := 21, j := 2, c := 84, twoK := 8 }, P := 67, k := 6 }], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 15, cp := 67, j := 1, c := 134, twoK := 8 }, P := 67, k := 17 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 67, cp := 1, j := 0, c := 1, twoK := 4 }, P := 67, k := 40 }], [], [{ f := { a := 335, cp := 1, j := 2, c := 4, twoK := 8 }, P := 67, k := 42 }], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 15, cp := 67, j := 1, c := 134, twoK := 8 }, P := 67, k := 53 }], [], [], [], [], [], [], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec15_2 : FaceRec :=
  { s := 289,
    a := [true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, false, true, true, true, true],
    f := [[], [], [], [], [], [], [{ f := { a := 15, cp := 67, j := 1, c := 134, twoK := 8 }, P := 67, k := 6 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 55, cp := 67, j := 1, c := 134, twoK := 8 }, P := 67, k := 35 }], [], [{ f := { a := 15, cp := 67, j := 1, c := 134, twoK := 8 }, P := 67, k := 37 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 67, cp := 1, j := 0, c := 1, twoK := 4 }, P := 67, k := 60 }], [], [{ f := { a := 335, cp := 1, j := 2, c := 4, twoK := 8 }, P := 67, k := 62 }], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec15_3 : FaceRec :=
  { s := 361,
    a := [true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, false],
    f := [[], [], [], [], [], [{ f := { a := 67, cp := 1, j := 0, c := 1, twoK := 4 }, P := 67, k := 5 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 35, cp := 2211, j := 0, c := 2211, twoK := 4 }, P := 67, k := 49 }], [], [], [], [{ f := { a := 335, cp := 3, j := 1, c := 6, twoK := 8 }, P := 67, k := 53 }], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 35, cp := 2211, j := 0, c := 2211, twoK := 4 }, P := 67, k := 66 }]] }

set_option maxRecDepth 400000 in
def rec15_4 : FaceRec :=
  { s := 529,
    a := [true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, false, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true],
    f := [[], [], [], [], [], [], [], [], [], [], [{ f := { a := 15, cp := 67, j := 1, c := 134, twoK := 8 }, P := 67, k := 10 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 67, cp := 1, j := 0, c := 1, twoK := 4 }, P := 67, k := 33 }], [], [{ f := { a := 335, cp := 1, j := 2, c := 4, twoK := 8 }, P := 67, k := 35 }], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 15, cp := 67, j := 1, c := 134, twoK := 8 }, P := 67, k := 46 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec15_5 : FaceRec :=
  { s := 841,
    a := [true, true, true, true, true, true, true, true, true, false, true, true, false, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, false],
    f := [[], [], [], [], [], [], [], [], [], [{ f := { a := 335, cp := 21, j := 0, c := 21, twoK := 4 }, P := 67, k := 9 }], [], [], [{ f := { a := 35, cp := 201, j := 0, c := 201, twoK := 4 }, P := 67, k := 12 }], [], [], [], [], [], [{ f := { a := 67, cp := 1, j := 0, c := 1, twoK := 4 }, P := 67, k := 18 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 35, cp := 201, j := 0, c := 201, twoK := 4 }, P := 67, k := 62 }], [], [], [], [{ f := { a := 335, cp := 3, j := 1, c := 6, twoK := 8 }, P := 67, k := 66 }]] }

set_option maxRecDepth 400000 in
def rec15_6 : FaceRec :=
  { s := 961,
    a := [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true],
    f := [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 67, cp := 67, j := 0, c := 67, twoK := 4 }, P := 67, k := 15 }], [], [], [], [{ f := { a := 335, cp := 3, j := 1, c := 6, twoK := 8 }, P := 67, k := 19 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 67, cp := 1, j := 0, c := 1, twoK := 4 }, P := 67, k := 38 }], [], [], [], [], [], [{ f := { a := 5159, cp := 5, j := 1, c := 10, twoK := 8 }, P := 67, k := 44 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec15_7 : FaceRec :=
  { s := 1201,
    a := [true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, false, true, true, true, true, true, true, true],
    f := [[], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 67, cp := 1, j := 0, c := 1, twoK := 4 }, P := 67, k := 11 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 67, cp := 67, j := 0, c := 67, twoK := 4 }, P := 67, k := 55 }], [], [], [], [{ f := { a := 335, cp := 3, j := 1, c := 6, twoK := 8 }, P := 67, k := 59 }], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec15_8 : FaceRec :=
  { s := 1369,
    a := [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, false, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true],
    f := [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 15, cp := 67, j := 1, c := 134, twoK := 8 }, P := 67, k := 16 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 67, cp := 1, j := 0, c := 1, twoK := 4 }, P := 67, k := 39 }], [], [{ f := { a := 335, cp := 1, j := 2, c := 4, twoK := 8 }, P := 67, k := 41 }], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 15, cp := 67, j := 1, c := 134, twoK := 8 }, P := 67, k := 52 }], [], [], [], [], [], [], [], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec15_9 : FaceRec :=
  { s := 1681,
    a := [true, false, true, true, true, false, true, true, true, true, true, true, true, true, true, false, true, true, false, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false],
    f := [[], [{ f := { a := 35, cp := 201, j := 0, c := 201, twoK := 4 }, P := 67, k := 1 }], [], [], [], [{ f := { a := 335, cp := 3, j := 1, c := 6, twoK := 8 }, P := 67, k := 5 }], [], [], [], [], [], [], [], [], [], [{ f := { a := 335, cp := 21, j := 0, c := 21, twoK := 4 }, P := 67, k := 15 }], [], [], [{ f := { a := 35, cp := 201, j := 0, c := 201, twoK := 4 }, P := 67, k := 18 }], [], [], [], [], [], [{ f := { a := 67, cp := 1, j := 0, c := 1, twoK := 4 }, P := 67, k := 24 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 55, cp := 469, j := 2, c := 1876, twoK := 8 }, P := 67, k := 66 }]] }

set_option maxRecDepth 400000 in
def rec15_10 : FaceRec :=
  { s := 1849,
    a := [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, false, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, false, true, true, true, true, true, true, true, true, true, true, false, true],
    f := [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 335, cp := 7, j := 1, c := 14, twoK := 8 }, P := 67, k := 16 }], [], [{ f := { a := 335, cp := 21, j := 2, c := 84, twoK := 8 }, P := 67, k := 18 }], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 15, cp := 67, j := 1, c := 134, twoK := 8 }, P := 67, k := 29 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 67, cp := 1, j := 0, c := 1, twoK := 4 }, P := 67, k := 52 }], [], [{ f := { a := 335, cp := 1, j := 2, c := 4, twoK := 8 }, P := 67, k := 54 }], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 15, cp := 67, j := 1, c := 134, twoK := 8 }, P := 67, k := 65 }], []] }

set_option maxRecDepth 400000 in
def rec15_11 : FaceRec :=
  { s := 2041,
    a := [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, false, true],
    f := [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 67, cp := 1, j := 0, c := 1, twoK := 4 }, P := 67, k := 17 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 335, cp := 33, j := 1, c := 66, twoK := 8 }, P := 67, k := 38 }], [], [], [], [], [], [], [], [{ f := { a := 335, cp := 11, j := 0, c := 11, twoK := 4 }, P := 67, k := 46 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 67, cp := 67, j := 0, c := 67, twoK := 4 }, P := 67, k := 61 }], [], [], [], [{ f := { a := 335, cp := 3, j := 1, c := 6, twoK := 8 }, P := 67, k := 65 }], []] }

set_option maxRecDepth 400000 in
def rec15_12 : FaceRec :=
  { s := 2209,
    a := [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, false, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true],
    f := [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 15, cp := 67, j := 1, c := 134, twoK := 8 }, P := 67, k := 22 }], [], [], [], [{ f := { a := 5159, cp := 3, j := 1, c := 6, twoK := 8 }, P := 67, k := 26 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 67, cp := 1, j := 0, c := 1, twoK := 4 }, P := 67, k := 45 }], [], [{ f := { a := 335, cp := 1, j := 2, c := 4, twoK := 8 }, P := 67, k := 47 }], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 15, cp := 67, j := 1, c := 134, twoK := 8 }, P := 67, k := 58 }], [], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec15_13 : FaceRec :=
  { s := 2521,
    a := [true, true, true, true, true, true, true, false, true, true, true, false, true, true, true, true, true, true, true, true, true, false, true, true, false, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true],
    f := [[], [], [], [], [], [], [], [{ f := { a := 35, cp := 201, j := 0, c := 201, twoK := 4 }, P := 67, k := 7 }], [], [], [], [{ f := { a := 335, cp := 3, j := 1, c := 6, twoK := 8 }, P := 67, k := 11 }], [], [], [], [], [], [], [], [], [], [{ f := { a := 335, cp := 21, j := 0, c := 21, twoK := 4 }, P := 67, k := 21 }], [], [], [{ f := { a := 35, cp := 201, j := 0, c := 201, twoK := 4 }, P := 67, k := 24 }], [], [], [], [], [], [{ f := { a := 67, cp := 1, j := 0, c := 1, twoK := 4 }, P := 67, k := 30 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 5159, cp := 5, j := 0, c := 5, twoK := 4 }, P := 67, k := 55 }], [], [], [], [], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec15_14 : FaceRec :=
  { s := 2641,
    a := [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true],
    f := [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 67, cp := 67, j := 0, c := 67, twoK := 4 }, P := 67, k := 27 }], [], [], [], [{ f := { a := 335, cp := 3, j := 1, c := 6, twoK := 8 }, P := 67, k := 31 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 67, cp := 1, j := 0, c := 1, twoK := 4 }, P := 67, k := 50 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec15_15 : FaceRec :=
  { s := 2689,
    a := [true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, false, true, true, true, true, true, true, true, true, false, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, false, true, true, true, true, true, true],
    f := [[], [], [], [], [{ f := { a := 15, cp := 67, j := 1, c := 134, twoK := 8 }, P := 67, k := 4 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 335, cp := 7, j := 1, c := 14, twoK := 8 }, P := 67, k := 22 }], [], [{ f := { a := 335, cp := 21, j := 2, c := 84, twoK := 8 }, P := 67, k := 24 }], [], [], [], [], [], [], [], [], [{ f := { a := 55, cp := 469, j := 0, c := 469, twoK := 4 }, P := 67, k := 33 }], [], [{ f := { a := 15, cp := 67, j := 1, c := 134, twoK := 8 }, P := 67, k := 35 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 67, cp := 1, j := 0, c := 1, twoK := 4 }, P := 67, k := 58 }], [], [{ f := { a := 335, cp := 1, j := 2, c := 4, twoK := 8 }, P := 67, k := 60 }], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec15_16 : FaceRec :=
  { s := 2809,
    a := [true, true, true, true, true, true, true, true, true, true, true, false, true, false, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true],
    f := [[], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 67, cp := 1, j := 0, c := 1, twoK := 4 }, P := 67, k := 11 }], [], [{ f := { a := 335, cp := 1, j := 2, c := 4, twoK := 8 }, P := 67, k := 13 }], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 15, cp := 67, j := 1, c := 134, twoK := 8 }, P := 67, k := 24 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 15, cp := 67, j := 1, c := 134, twoK := 8 }, P := 67, k := 55 }], [], [], [], [], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec15_17 : FaceRec :=
  { s := 3361,
    a := [true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, false, true, true, true, true, true, true, true, true, true, false, true, true, false, true, true, false, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, false, true],
    f := [[], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 35, cp := 201, j := 0, c := 201, twoK := 4 }, P := 67, k := 13 }], [], [], [], [{ f := { a := 335, cp := 3, j := 1, c := 6, twoK := 8 }, P := 67, k := 17 }], [], [], [], [], [], [], [], [], [], [{ f := { a := 335, cp := 21, j := 0, c := 21, twoK := 4 }, P := 67, k := 27 }], [], [], [{ f := { a := 35, cp := 201, j := 0, c := 201, twoK := 4 }, P := 67, k := 30 }], [], [], [{ f := { a := 335, cp := 231, j := 0, c := 231, twoK := 4 }, P := 67, k := 33 }], [], [], [{ f := { a := 67, cp := 1, j := 0, c := 1, twoK := 4 }, P := 67, k := 36 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 335, cp := 33, j := 1, c := 66, twoK := 8 }, P := 67, k := 57 }], [], [], [], [], [], [], [], [{ f := { a := 335, cp := 11, j := 0, c := 11, twoK := 4 }, P := 67, k := 65 }], []] }

set_option maxRecDepth 400000 in
def rec15_18 : FaceRec :=
  { s := 3481,
    a := [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true],
    f := [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 67, cp := 67, j := 0, c := 67, twoK := 4 }, P := 67, k := 33 }], [], [], [], [{ f := { a := 335, cp := 3, j := 1, c := 6, twoK := 8 }, P := 67, k := 37 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 67, cp := 1, j := 0, c := 1, twoK := 4 }, P := 67, k := 56 }], [], [], [], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec15_19 : FaceRec :=
  { s := 3529,
    a := [true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, false, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, false],
    f := [[], [], [], [], [], [], [], [], [], [], [{ f := { a := 15, cp := 67, j := 1, c := 134, twoK := 8 }, P := 67, k := 10 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 335, cp := 7, j := 1, c := 14, twoK := 8 }, P := 67, k := 28 }], [], [{ f := { a := 335, cp := 21, j := 2, c := 84, twoK := 8 }, P := 67, k := 30 }], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 15, cp := 67, j := 1, c := 134, twoK := 8 }, P := 67, k := 41 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 67, cp := 1, j := 0, c := 1, twoK := 4 }, P := 67, k := 64 }], [], [{ f := { a := 335, cp := 1, j := 2, c := 4, twoK := 8 }, P := 67, k := 66 }]] }

set_option maxRecDepth 400000 in
def rec15_20 : FaceRec :=
  { s := 3721,
    a := [true, true, true, true, true, true, false, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true],
    f := [[], [], [], [], [], [], [{ f := { a := 67, cp := 67, j := 0, c := 67, twoK := 4 }, P := 67, k := 6 }], [], [], [], [{ f := { a := 335, cp := 3, j := 1, c := 6, twoK := 8 }, P := 67, k := 10 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 67, cp := 1, j := 0, c := 1, twoK := 4 }, P := 67, k := 29 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec15_21 : FaceRec :=
  { s := 4321,
    a := [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true],
    f := [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 67, cp := 67, j := 0, c := 67, twoK := 4 }, P := 67, k := 39 }], [], [], [], [{ f := { a := 335, cp := 3, j := 1, c := 6, twoK := 8 }, P := 67, k := 43 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 67, cp := 1, j := 0, c := 1, twoK := 4 }, P := 67, k := 62 }], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec15_22 : FaceRec :=
  { s := 4489,
    a := [false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, false, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true],
    f := [[{ f := { a := 15, cp := 67, j := 1, c := 134, twoK := 8 }, P := 67, k := 0 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 67, cp := 1, j := 0, c := 1, twoK := 4 }, P := 67, k := 23 }], [], [{ f := { a := 335, cp := 1, j := 2, c := 4, twoK := 8 }, P := 67, k := 25 }], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 15, cp := 67, j := 1, c := 134, twoK := 8 }, P := 67, k := 36 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec15_23 : FaceRec :=
  { s := 5041,
    a := [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, false, true, true, true, true, true, true, true, true, true, false, true, true, false, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true],
    f := [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 35, cp := 201, j := 0, c := 201, twoK := 4 }, P := 67, k := 25 }], [], [], [], [{ f := { a := 335, cp := 3, j := 1, c := 6, twoK := 8 }, P := 67, k := 29 }], [], [], [], [], [], [], [], [], [], [{ f := { a := 335, cp := 21, j := 0, c := 21, twoK := 4 }, P := 67, k := 39 }], [], [], [{ f := { a := 35, cp := 201, j := 0, c := 201, twoK := 4 }, P := 67, k := 42 }], [], [], [], [], [], [{ f := { a := 67, cp := 1, j := 0, c := 1, twoK := 4 }, P := 67, k := 48 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec15_24 : FaceRec :=
  { s := 5161,
    a := [true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true],
    f := [[], [{ f := { a := 67, cp := 1, j := 0, c := 1, twoK := 4 }, P := 67, k := 1 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 67, cp := 67, j := 0, c := 67, twoK := 4 }, P := 67, k := 45 }], [], [], [], [{ f := { a := 335, cp := 3, j := 1, c := 6, twoK := 8 }, P := 67, k := 49 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec15_25 : FaceRec :=
  { s := 5329,
    a := [true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, false, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true],
    f := [[], [], [], [], [], [], [{ f := { a := 15, cp := 67, j := 1, c := 134, twoK := 8 }, P := 67, k := 6 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 67, cp := 1, j := 0, c := 1, twoK := 4 }, P := 67, k := 29 }], [], [{ f := { a := 335, cp := 1, j := 2, c := 4, twoK := 8 }, P := 67, k := 31 }], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 15, cp := 67, j := 1, c := 134, twoK := 8 }, P := 67, k := 42 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec15_26 : FaceRec :=
  { s := 5569,
    a := [true, true, false, true, false, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true],
    f := [[], [], [{ f := { a := 67, cp := 1, j := 0, c := 1, twoK := 4 }, P := 67, k := 2 }], [], [{ f := { a := 335, cp := 1, j := 2, c := 4, twoK := 8 }, P := 67, k := 4 }], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 15, cp := 67, j := 1, c := 134, twoK := 8 }, P := 67, k := 15 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 55, cp := 67, j := 1, c := 134, twoK := 8 }, P := 67, k := 44 }], [], [{ f := { a := 15, cp := 67, j := 1, c := 134, twoK := 8 }, P := 67, k := 46 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec15_27 : FaceRec :=
  { s := 6001,
    a := [true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true],
    f := [[], [], [], [], [], [], [], [{ f := { a := 67, cp := 1, j := 0, c := 1, twoK := 4 }, P := 67, k := 7 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 335, cp := 33, j := 1, c := 66, twoK := 8 }, P := 67, k := 28 }], [], [], [], [], [], [], [], [{ f := { a := 335, cp := 11, j := 0, c := 11, twoK := 4 }, P := 67, k := 36 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 67, cp := 67, j := 0, c := 67, twoK := 4 }, P := 67, k := 51 }], [], [], [], [{ f := { a := 335, cp := 3, j := 1, c := 6, twoK := 8 }, P := 67, k := 55 }], [], [], [], [], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec15_28 : FaceRec :=
  { s := 6169,
    a := [true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, false, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true],
    f := [[], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 15, cp := 67, j := 1, c := 134, twoK := 8 }, P := 67, k := 12 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 67, cp := 1, j := 0, c := 1, twoK := 4 }, P := 67, k := 35 }], [], [{ f := { a := 335, cp := 1, j := 2, c := 4, twoK := 8 }, P := 67, k := 37 }], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 15, cp := 67, j := 1, c := 134, twoK := 8 }, P := 67, k := 48 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec15_29 : FaceRec :=
  { s := 6241,
    a := [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true],
    f := [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 67, cp := 67, j := 0, c := 67, twoK := 4 }, P := 67, k := 24 }], [], [], [], [{ f := { a := 335, cp := 3, j := 1, c := 6, twoK := 8 }, P := 67, k := 28 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 67, cp := 1, j := 0, c := 1, twoK := 4 }, P := 67, k := 47 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec15_30 : FaceRec :=
  { s := 6889,
    a := [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, false, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, false, true, true, true, true, true, true, true, true, false, true, false, false],
    f := [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 67, cp := 1, j := 0, c := 1, twoK := 4 }, P := 67, k := 21 }], [], [{ f := { a := 335, cp := 1, j := 2, c := 4, twoK := 8 }, P := 67, k := 23 }], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 15, cp := 67, j := 1, c := 134, twoK := 8 }, P := 67, k := 34 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 335, cp := 7, j := 1, c := 14, twoK := 8 }, P := 67, k := 52 }], [], [{ f := { a := 335, cp := 21, j := 2, c := 84, twoK := 8 }, P := 67, k := 54 }], [], [], [], [], [], [], [], [], [{ f := { a := 55, cp := 67, j := 1, c := 134, twoK := 8 }, P := 67, k := 63 }], [], [{ f := { a := 15, cp := 67, j := 1, c := 134, twoK := 8 }, P := 67, k := 65 }], [{ f := { a := 2211, cp := 35, j := 0, c := 35, twoK := 4 }, P := 67, k := 66 }]] }

set_option maxRecDepth 400000 in
def rec15_31 : FaceRec :=
  { s := 7561,
    a := [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, false, true, true, true, true, true, true, true, true, true, false, true, true, false, true, true, true, true, true, false],
    f := [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 35, cp := 201, j := 0, c := 201, twoK := 4 }, P := 67, k := 43 }], [], [], [], [{ f := { a := 335, cp := 3, j := 1, c := 6, twoK := 8 }, P := 67, k := 47 }], [], [], [], [], [], [], [], [], [], [{ f := { a := 335, cp := 21, j := 0, c := 21, twoK := 4 }, P := 67, k := 57 }], [], [], [{ f := { a := 35, cp := 201, j := 0, c := 201, twoK := 4 }, P := 67, k := 60 }], [], [], [], [], [], [{ f := { a := 67, cp := 1, j := 0, c := 1, twoK := 4 }, P := 67, k := 66 }]] }

set_option maxRecDepth 400000 in
def rec15_32 : FaceRec :=
  { s := 7681,
    a := [false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true],
    f := [[{ f := { a := 335, cp := 3, j := 1, c := 6, twoK := 8 }, P := 67, k := 0 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 67, cp := 1, j := 0, c := 1, twoK := 4 }, P := 67, k := 19 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 67, cp := 67, j := 0, c := 67, twoK := 4 }, P := 67, k := 63 }], [], [], []] }

set_option maxRecDepth 400000 in
def rec15_33 : FaceRec :=
  { s := 7921,
    a := [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true],
    f := [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 67, cp := 67, j := 0, c := 67, twoK := 4 }, P := 67, k := 36 }], [], [], [], [{ f := { a := 335, cp := 3, j := 1, c := 6, twoK := 8 }, P := 67, k := 40 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 67, cp := 1, j := 0, c := 1, twoK := 4 }, P := 67, k := 59 }], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec15_34 : FaceRec :=
  { s := 8089,
    a := [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, false, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true],
    f := [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 67, cp := 1, j := 0, c := 1, twoK := 4 }, P := 67, k := 20 }], [], [{ f := { a := 335, cp := 1, j := 2, c := 4, twoK := 8 }, P := 67, k := 22 }], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 15, cp := 67, j := 1, c := 134, twoK := 8 }, P := 67, k := 33 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 15, cp := 67, j := 1, c := 134, twoK := 8 }, P := 67, k := 64 }], [], []] }

set_option maxRecDepth 400000 in
def rec15_35 : FaceRec :=
  { s := 8761,
    a := [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true],
    f := [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 67, cp := 67, j := 0, c := 67, twoK := 4 }, P := 67, k := 42 }], [], [], [], [{ f := { a := 335, cp := 3, j := 1, c := 6, twoK := 8 }, P := 67, k := 46 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 67, cp := 1, j := 0, c := 1, twoK := 4 }, P := 67, k := 65 }], []] }

/-- The thirty six records of the prime 67. -/
def data15 : List FaceRec :=
  [rec15_0, rec15_1, rec15_2, rec15_3, rec15_4, rec15_5, rec15_6, rec15_7, rec15_8, rec15_9, rec15_10, rec15_11, rec15_12, rec15_13, rec15_14, rec15_15, rec15_16, rec15_17, rec15_18, rec15_19, rec15_20, rec15_21, rec15_22, rec15_23, rec15_24, rec15_25, rec15_26, rec15_27, rec15_28, rec15_29, rec15_30, rec15_31, rec15_32, rec15_33, rec15_34, rec15_35]

/-- The modulus of stage 15: 9240 * 3401870801333448941939. -/
def M15 : Nat := 9240 * 3401870801333448941939

-- Every base class has a record.
set_option maxRecDepth 400000 in
theorem data15_classes : ∀ s ∈ residualClasses, ∃ e ∈ data15, e.s = s := by
  decide

-- Every residue that is not allowed stores a progression with period 67 and
-- offset the residue.
set_option maxRecDepth 400000 in
theorem data15_cells : ∀ e ∈ data15, ∀ t < 67, e.a.getD t false = false →
    ∃ g, g ∈ e.f.getD t ([] : List Nine.Stage4Data.Prog4) ∧ g.P = 67 ∧ g.k = t := by
  decide

-- The facts of every stored face progression.
set_option maxRecDepth 400000 in
theorem data15_facts : ∀ e ∈ data15, ∀ c ∈ e.f, ∀ g ∈ c, FaceFacts 67 e.s g := by
  decide

-- The tables hold 2248 allowed residues and the records store 164
-- face progressions.
set_option maxRecDepth 400000 in
theorem counts15 :
    (data15.flatMap (fun e => e.a)).count true = 2248 ∧
      (data15.flatMap (fun e => e.f.flatMap id)).length = 164 := by
  decide

/-- An integer is undecided after stage 15 when it is undecided after stage
    14 and the residue of its index modulo 67 is allowed. -/
def Residual15 (n : Nat) : Prop :=
  Residual14 n ∧ InFaceTables data15 67 M15 n = true

/-- The cover of stage 15. -/
theorem reduce15 (n : Nat) (hn : 2 ≤ n) (h : ¬ Residual15 n) : Solvable n :=
  face_stage Residual14 reduce14 67 3401870801333448941939 M15 (by decide) (by decide) (by decide) (by decide)
    data15 data15_classes data15_cells data15_facts n hn h

/-- A least counterexample is undecided after stage 15. -/
theorem least15 (n : Nat) (hn : 2 ≤ n) (h : ¬ Solvable n) (_hmin : ∀ m, 2 ≤ m → m < n → Solvable m) :
    Residual15 n :=
  Classical.byContradiction (fun hc => h (reduce15 n hn hc))

#print axioms data15_classes
#print axioms data15_cells
#print axioms data15_facts
#print axioms counts15
#print axioms reduce15
#print axioms least15

end Nine.Stage15
