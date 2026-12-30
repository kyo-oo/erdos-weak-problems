import Proofs.Stage5

/- Stage 6: the prime 29 by faces (Proofs/Faces.lean).

   The records store 209 face progressions and the tables hold 835
   allowed residues modulo 29. An integer is undecided after stage 6 when it
   is undecided after stage 5 and the residue of its index modulo 29 is
   allowed for its base class. Every integer at least two that is not undecided
   after stage 6 is solvable, and a least counterexample is undecided after
   stage 6. Every statement is unconditional. -/
namespace Nine.Stage6
open Nine.Fractions Nine.Straus Nine.Cover Nine.Faces Nine.Stage4Data Nine.Stage5

-- The thirty six records of the prime 29.
set_option maxRecDepth 400000 in
def rec6_0 : FaceRec :=
  { s := 1,
    a := [true, true, true, false, true, true, true, true, false, true, true, true, false, true, false, true, true, true, true, true, true, true, true, true, false, true, true, true, true],
    f := [[], [], [], [{ f := { a := 3, cp := 29, j := 0, c := 29, twoK := 4 }, P := 29, k := 3 }], [], [], [], [], [{ f := { a := 3, cp := 29, j := 0, c := 29, twoK := 4 }, P := 29, k := 8 }], [], [], [], [{ f := { a := 15, cp := 29, j := 2, c := 116, twoK := 8 }, P := 29, k := 12 }], [], [{ f := { a := 87, cp := 1, j := 1, c := 2, twoK := 8 }, P := 29, k := 14 }], [], [], [], [], [], [], [], [], [], [{ f := { a := 87, cp := 11, j := 2, c := 44, twoK := 8 }, P := 29, k := 24 }], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec6_1 : FaceRec :=
  { s := 169,
    a := [true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, false, false, true, true, false, true, false, true, true, true, true],
    f := [[], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 29, j := 0, c := 29, twoK := 4 }, P := 29, k := 13 }], [], [], [], [], [{ f := { a := 3, cp := 29, j := 0, c := 29, twoK := 4 }, P := 29, k := 18 }], [{ f := { a := 11, cp := 87, j := 0, c := 87, twoK := 4 }, P := 29, k := 19 }], [], [], [{ f := { a := 15, cp := 29, j := 0, c := 29, twoK := 4 }, P := 29, k := 22 }], [], [{ f := { a := 87, cp := 1, j := 1, c := 2, twoK := 8 }, P := 29, k := 24 }], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec6_2 : FaceRec :=
  { s := 289,
    a := [true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, false, false, true, true, false, true, false, true],
    f := [[], [{ f := { a := 203, cp := 3, j := 0, c := 3, twoK := 4 }, P := 29, k := 1 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 29, j := 0, c := 29, twoK := 4 }, P := 29, k := 16 }], [], [], [], [], [{ f := { a := 3, cp := 29, j := 0, c := 29, twoK := 4 }, P := 29, k := 21 }], [{ f := { a := 11, cp := 145, j := 0, c := 145, twoK := 4 }, P := 29, k := 22 }], [], [], [{ f := { a := 15, cp := 29, j := 0, c := 29, twoK := 4 }, P := 29, k := 25 }], [], [{ f := { a := 87, cp := 1, j := 1, c := 2, twoK := 8 }, P := 29, k := 27 }], []] }

set_option maxRecDepth 400000 in
def rec6_3 : FaceRec :=
  { s := 361,
    a := [true, false, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, false, true, true, true, false, false, false, true, true, true, true, true],
    f := [[], [{ f := { a := 87, cp := 7, j := 1, c := 14, twoK := 8 }, P := 29, k := 1 }], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 29, j := 0, c := 29, twoK := 4 }, P := 29, k := 12 }], [], [], [], [], [{ f := { a := 3, cp := 29, j := 0, c := 29, twoK := 4 }, P := 29, k := 17 }], [], [], [], [{ f := { a := 15, cp := 29, j := 2, c := 116, twoK := 8 }, P := 29, k := 21 }], [{ f := { a := 55, cp := 29, j := 2, c := 116, twoK := 8 }, P := 29, k := 22 }], [{ f := { a := 87, cp := 1, j := 1, c := 2, twoK := 8 }, P := 29, k := 23 }], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec6_4 : FaceRec :=
  { s := 529,
    a := [true, true, false, true, false, true, true, true, true, true, true, false, true, true, false, true, true, true, true, true, true, true, false, false, true, true, false, false, true],
    f := [[], [], [{ f := { a := 15, cp := 29, j := 0, c := 29, twoK := 4 }, P := 29, k := 2 }], [], [{ f := { a := 87, cp := 1, j := 1, c := 2, twoK := 8 }, P := 29, k := 4 }], [], [], [], [], [], [], [{ f := { a := 87, cp := 7, j := 1, c := 14, twoK := 8 }, P := 29, k := 11 }], [], [], [{ f := { a := 87, cp := 11, j := 2, c := 44, twoK := 8 }, P := 29, k := 14 }], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 29, j := 0, c := 29, twoK := 4 }, P := 29, k := 22 }], [{ f := { a := 87, cp := 77, j := 2, c := 308, twoK := 8 }, P := 29, k := 23 }], [], [], [{ f := { a := 87, cp := 77, j := 0, c := 77, twoK := 4 }, P := 29, k := 26 }], [{ f := { a := 3, cp := 29, j := 0, c := 29, twoK := 4 }, P := 29, k := 27 }], []] }

set_option maxRecDepth 400000 in
def rec6_5 : FaceRec :=
  { s := 841,
    a := [false, false, true, true, false, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true],
    f := [[{ f := { a := 3, cp := 29, j := 0, c := 29, twoK := 4 }, P := 29, k := 0 }], [{ f := { a := 11, cp := 29, j := 0, c := 29, twoK := 4 }, P := 29, k := 1 }], [], [], [{ f := { a := 15, cp := 29, j := 2, c := 116, twoK := 8 }, P := 29, k := 4 }], [], [{ f := { a := 87, cp := 1, j := 1, c := 2, twoK := 8 }, P := 29, k := 6 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 29, j := 0, c := 29, twoK := 4 }, P := 29, k := 24 }], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec6_6 : FaceRec :=
  { s := 961,
    a := [true, true, true, false, false, true, true, false, true, false, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true],
    f := [[], [], [], [{ f := { a := 3, cp := 29, j := 0, c := 29, twoK := 4 }, P := 29, k := 3 }], [{ f := { a := 11, cp := 87, j := 0, c := 87, twoK := 4 }, P := 29, k := 4 }], [], [], [{ f := { a := 15, cp := 29, j := 2, c := 116, twoK := 8 }, P := 29, k := 7 }], [], [{ f := { a := 87, cp := 1, j := 1, c := 2, twoK := 8 }, P := 29, k := 9 }], [], [], [{ f := { a := 203, cp := 3, j := 0, c := 3, twoK := 4 }, P := 29, k := 12 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 29, j := 0, c := 29, twoK := 4 }, P := 29, k := 27 }], []] }

set_option maxRecDepth 400000 in
def rec6_7 : FaceRec :=
  { s := 1201,
    a := [true, true, true, true, false, true, true, true, true, false, true, true, true, false, true, false, true, true, true, true, true, true, false, true, false, true, true, true, true],
    f := [[], [], [], [], [{ f := { a := 3, cp := 29, j := 0, c := 29, twoK := 4 }, P := 29, k := 4 }], [], [], [], [], [{ f := { a := 3, cp := 29, j := 0, c := 29, twoK := 4 }, P := 29, k := 9 }], [], [], [], [{ f := { a := 15, cp := 29, j := 2, c := 116, twoK := 8 }, P := 29, k := 13 }], [], [{ f := { a := 87, cp := 1, j := 1, c := 2, twoK := 8 }, P := 29, k := 15 }], [], [], [], [], [], [], [{ f := { a := 87, cp := 7, j := 1, c := 14, twoK := 8 }, P := 29, k := 22 }], [], [{ f := { a := 319, cp := 5, j := 0, c := 5, twoK := 4 }, P := 29, k := 24 }], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec6_8 : FaceRec :=
  { s := 1369,
    a := [true, true, true, false, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, false, false, true, true, false, false, false, true, true, true],
    f := [[], [], [], [{ f := { a := 87, cp := 7, j := 1, c := 14, twoK := 8 }, P := 29, k := 3 }], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 29, j := 0, c := 29, twoK := 4 }, P := 29, k := 14 }], [], [], [], [], [{ f := { a := 3, cp := 29, j := 0, c := 29, twoK := 4 }, P := 29, k := 19 }], [{ f := { a := 11, cp := 29, j := 0, c := 29, twoK := 4 }, P := 29, k := 20 }], [], [], [{ f := { a := 15, cp := 29, j := 0, c := 29, twoK := 4 }, P := 29, k := 23 }], [{ f := { a := 55, cp := 29, j := 0, c := 29, twoK := 4 }, P := 29, k := 24 }], [{ f := { a := 87, cp := 1, j := 1, c := 2, twoK := 8 }, P := 29, k := 25 }], [], [], []] }

set_option maxRecDepth 400000 in
def rec6_9 : FaceRec :=
  { s := 1681,
    a := [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, false, true, true, true, false, false, false, true],
    f := [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 29, j := 0, c := 29, twoK := 4 }, P := 29, k := 16 }], [], [], [], [], [{ f := { a := 3, cp := 29, j := 0, c := 29, twoK := 4 }, P := 29, k := 21 }], [], [], [], [{ f := { a := 15, cp := 29, j := 2, c := 116, twoK := 8 }, P := 29, k := 25 }], [{ f := { a := 55, cp := 29, j := 2, c := 116, twoK := 8 }, P := 29, k := 26 }], [{ f := { a := 87, cp := 1, j := 1, c := 2, twoK := 8 }, P := 29, k := 27 }], []] }

set_option maxRecDepth 400000 in
def rec6_10 : FaceRec :=
  { s := 1849,
    a := [true, true, false, true, true, true, false, true, false, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, false, true, true],
    f := [[], [], [{ f := { a := 3, cp := 29, j := 0, c := 29, twoK := 4 }, P := 29, k := 2 }], [], [], [], [{ f := { a := 15, cp := 29, j := 0, c := 29, twoK := 4 }, P := 29, k := 6 }], [], [{ f := { a := 87, cp := 1, j := 1, c := 2, twoK := 8 }, P := 29, k := 8 }], [], [], [], [], [], [], [], [], [], [{ f := { a := 87, cp := 11, j := 2, c := 44, twoK := 8 }, P := 29, k := 18 }], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 29, j := 0, c := 29, twoK := 4 }, P := 29, k := 26 }], [], []] }

set_option maxRecDepth 400000 in
def rec6_11 : FaceRec :=
  { s := 2041,
    a := [true, false, true, true, true, false, true, false, true, true, true, true, true, false, false, true, true, true, true, true, true, true, true, true, true, false, true, true, true],
    f := [[], [{ f := { a := 3, cp := 29, j := 0, c := 29, twoK := 4 }, P := 29, k := 1 }], [], [], [], [{ f := { a := 15, cp := 29, j := 2, c := 116, twoK := 8 }, P := 29, k := 5 }], [], [{ f := { a := 87, cp := 1, j := 1, c := 2, twoK := 8 }, P := 29, k := 7 }], [], [], [], [], [], [{ f := { a := 319, cp := 1, j := 2, c := 4, twoK := 8 }, P := 29, k := 13 }], [{ f := { a := 87, cp := 7, j := 1, c := 14, twoK := 8 }, P := 29, k := 14 }], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 29, j := 0, c := 29, twoK := 4 }, P := 29, k := 25 }], [], [], []] }

set_option maxRecDepth 400000 in
def rec6_12 : FaceRec :=
  { s := 2209,
    a := [true, true, true, true, true, true, false, true, true, true, true, false, false, true, true, false, true, false, true, true, true, true, true, true, false, true, true, true, true],
    f := [[], [], [], [], [], [], [{ f := { a := 3, cp := 29, j := 0, c := 29, twoK := 4 }, P := 29, k := 6 }], [], [], [], [], [{ f := { a := 3, cp := 29, j := 0, c := 29, twoK := 4 }, P := 29, k := 11 }], [{ f := { a := 11, cp := 435, j := 0, c := 435, twoK := 4 }, P := 29, k := 12 }], [], [], [{ f := { a := 15, cp := 29, j := 0, c := 29, twoK := 4 }, P := 29, k := 15 }], [], [{ f := { a := 87, cp := 1, j := 1, c := 2, twoK := 8 }, P := 29, k := 17 }], [], [], [], [], [], [], [{ f := { a := 87, cp := 7, j := 1, c := 14, twoK := 8 }, P := 29, k := 24 }], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec6_13 : FaceRec :=
  { s := 2521,
    a := [true, true, true, true, true, true, true, true, false, true, true, true, true, false, true, true, true, false, true, false, true, true, true, true, true, true, true, true, false],
    f := [[], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 29, j := 0, c := 29, twoK := 4 }, P := 29, k := 8 }], [], [], [], [], [{ f := { a := 3, cp := 29, j := 0, c := 29, twoK := 4 }, P := 29, k := 13 }], [], [], [], [{ f := { a := 15, cp := 29, j := 2, c := 116, twoK := 8 }, P := 29, k := 17 }], [], [{ f := { a := 87, cp := 1, j := 1, c := 2, twoK := 8 }, P := 29, k := 19 }], [], [], [], [], [], [], [], [], [{ f := { a := 319, cp := 5, j := 0, c := 5, twoK := 4 }, P := 29, k := 28 }]] }

set_option maxRecDepth 400000 in
def rec6_14 : FaceRec :=
  { s := 2641,
    a := [true, true, true, false, true, true, true, true, true, true, true, false, true, true, true, true, false, true, true, true, false, true, false, true, true, false, true, true, true],
    f := [[], [], [], [{ f := { a := 87, cp := 11, j := 2, c := 44, twoK := 8 }, P := 29, k := 3 }], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 29, j := 0, c := 29, twoK := 4 }, P := 29, k := 11 }], [], [], [], [], [{ f := { a := 3, cp := 29, j := 0, c := 29, twoK := 4 }, P := 29, k := 16 }], [], [], [], [{ f := { a := 15, cp := 29, j := 2, c := 116, twoK := 8 }, P := 29, k := 20 }], [], [{ f := { a := 87, cp := 1, j := 1, c := 2, twoK := 8 }, P := 29, k := 22 }], [], [], [{ f := { a := 203, cp := 3, j := 0, c := 3, twoK := 4 }, P := 29, k := 25 }], [], [], []] }

set_option maxRecDepth 400000 in
def rec6_15 : FaceRec :=
  { s := 2689,
    a := [false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, false, false, true, true, false, false],
    f := [[{ f := { a := 87, cp := 1, j := 1, c := 2, twoK := 8 }, P := 29, k := 0 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 29, j := 0, c := 29, twoK := 4 }, P := 29, k := 18 }], [], [], [], [], [{ f := { a := 3, cp := 29, j := 0, c := 29, twoK := 4 }, P := 29, k := 23 }], [{ f := { a := 11, cp := 29, j := 0, c := 29, twoK := 4 }, P := 29, k := 24 }], [], [], [{ f := { a := 15, cp := 29, j := 0, c := 29, twoK := 4 }, P := 29, k := 27 }], [{ f := { a := 55, cp := 29, j := 0, c := 29, twoK := 4 }, P := 29, k := 28 }]] }

set_option maxRecDepth 400000 in
def rec6_16 : FaceRec :=
  { s := 2809,
    a := [true, false, true, false, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, false, false, true],
    f := [[], [{ f := { a := 15, cp := 29, j := 0, c := 29, twoK := 4 }, P := 29, k := 1 }], [], [{ f := { a := 87, cp := 1, j := 1, c := 2, twoK := 8 }, P := 29, k := 3 }], [], [], [{ f := { a := 203, cp := 3, j := 0, c := 3, twoK := 4 }, P := 29, k := 6 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 29, j := 0, c := 29, twoK := 4 }, P := 29, k := 21 }], [], [], [], [], [{ f := { a := 3, cp := 29, j := 0, c := 29, twoK := 4 }, P := 29, k := 26 }], [{ f := { a := 11, cp := 87, j := 0, c := 87, twoK := 4 }, P := 29, k := 27 }], []] }

set_option maxRecDepth 400000 in
def rec6_17 : FaceRec :=
  { s := 3361,
    a := [false, true, true, true, true, false, true, true, true, false, true, false, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true],
    f := [[{ f := { a := 3, cp := 29, j := 0, c := 29, twoK := 4 }, P := 29, k := 0 }], [], [], [], [], [{ f := { a := 3, cp := 29, j := 0, c := 29, twoK := 4 }, P := 29, k := 5 }], [], [], [], [{ f := { a := 15, cp := 29, j := 2, c := 116, twoK := 8 }, P := 29, k := 9 }], [], [{ f := { a := 87, cp := 1, j := 1, c := 2, twoK := 8 }, P := 29, k := 11 }], [], [], [], [], [], [{ f := { a := 203, cp := 33, j := 0, c := 33, twoK := 4 }, P := 29, k := 17 }], [], [], [], [], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec6_18 : FaceRec :=
  { s := 3481,
    a := [true, true, true, false, true, true, true, true, false, false, true, true, false, true, false, true, true, false, true, true, true, true, true, true, true, true, true, true, true],
    f := [[], [], [], [{ f := { a := 3, cp := 29, j := 0, c := 29, twoK := 4 }, P := 29, k := 3 }], [], [], [], [], [{ f := { a := 3, cp := 29, j := 0, c := 29, twoK := 4 }, P := 29, k := 8 }], [{ f := { a := 11, cp := 29, j := 0, c := 29, twoK := 4 }, P := 29, k := 9 }], [], [], [{ f := { a := 15, cp := 29, j := 2, c := 116, twoK := 8 }, P := 29, k := 12 }], [], [{ f := { a := 87, cp := 1, j := 1, c := 2, twoK := 8 }, P := 29, k := 14 }], [], [], [{ f := { a := 203, cp := 3, j := 0, c := 3, twoK := 4 }, P := 29, k := 17 }], [], [], [], [], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec6_19 : FaceRec :=
  { s := 3529,
    a := [true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, false, false, true, true, false, true, false, true, true, true, true, true, true, true],
    f := [[], [], [], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 29, j := 0, c := 29, twoK := 4 }, P := 29, k := 10 }], [], [], [], [], [{ f := { a := 3, cp := 29, j := 0, c := 29, twoK := 4 }, P := 29, k := 15 }], [{ f := { a := 11, cp := 435, j := 0, c := 435, twoK := 4 }, P := 29, k := 16 }], [], [], [{ f := { a := 15, cp := 29, j := 0, c := 29, twoK := 4 }, P := 29, k := 19 }], [], [{ f := { a := 87, cp := 1, j := 1, c := 2, twoK := 8 }, P := 29, k := 21 }], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec6_20 : FaceRec :=
  { s := 3721,
    a := [true, true, true, true, true, true, true, true, true, false, true, true, true, true, false, true, true, true, false, true, false, true, true, true, true, true, true, false, true],
    f := [[], [], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 29, j := 0, c := 29, twoK := 4 }, P := 29, k := 9 }], [], [], [], [], [{ f := { a := 3, cp := 29, j := 0, c := 29, twoK := 4 }, P := 29, k := 14 }], [], [], [], [{ f := { a := 15, cp := 29, j := 2, c := 116, twoK := 8 }, P := 29, k := 18 }], [], [{ f := { a := 87, cp := 1, j := 1, c := 2, twoK := 8 }, P := 29, k := 20 }], [], [], [], [], [], [], [{ f := { a := 87, cp := 7, j := 1, c := 14, twoK := 8 }, P := 29, k := 27 }], []] }

set_option maxRecDepth 400000 in
def rec6_21 : FaceRec :=
  { s := 4321,
    a := [false, true, true, true, false, false, false, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true],
    f := [[{ f := { a := 3, cp := 29, j := 0, c := 29, twoK := 4 }, P := 29, k := 0 }], [], [], [], [{ f := { a := 15, cp := 29, j := 2, c := 116, twoK := 8 }, P := 29, k := 4 }], [{ f := { a := 55, cp := 29, j := 2, c := 116, twoK := 8 }, P := 29, k := 5 }], [{ f := { a := 87, cp := 1, j := 1, c := 2, twoK := 8 }, P := 29, k := 6 }], [], [], [{ f := { a := 203, cp := 3, j := 0, c := 3, twoK := 4 }, P := 29, k := 9 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 29, j := 0, c := 29, twoK := 4 }, P := 29, k := 24 }], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec6_22 : FaceRec :=
  { s := 4489,
    a := [true, true, true, true, true, false, true, true, true, true, false, true, true, true, false, true, false, true, true, false, true, true, true, true, true, true, false, true, true],
    f := [[], [], [], [], [], [{ f := { a := 3, cp := 29, j := 0, c := 29, twoK := 4 }, P := 29, k := 5 }], [], [], [], [], [{ f := { a := 3, cp := 29, j := 0, c := 29, twoK := 4 }, P := 29, k := 10 }], [], [], [], [{ f := { a := 15, cp := 29, j := 0, c := 29, twoK := 4 }, P := 29, k := 14 }], [], [{ f := { a := 87, cp := 1, j := 1, c := 2, twoK := 8 }, P := 29, k := 16 }], [], [], [{ f := { a := 203, cp := 3, j := 0, c := 3, twoK := 4 }, P := 29, k := 19 }], [], [], [], [], [], [], [{ f := { a := 87, cp := 11, j := 2, c := 44, twoK := 8 }, P := 29, k := 26 }], [], []] }

set_option maxRecDepth 400000 in
def rec6_23 : FaceRec :=
  { s := 5041,
    a := [true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, false, true, true, true, false, true, false, true, true, true, true],
    f := [[], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 29, j := 0, c := 29, twoK := 4 }, P := 29, k := 13 }], [], [], [], [], [{ f := { a := 3, cp := 29, j := 0, c := 29, twoK := 4 }, P := 29, k := 18 }], [], [], [], [{ f := { a := 15, cp := 29, j := 2, c := 116, twoK := 8 }, P := 29, k := 22 }], [], [{ f := { a := 87, cp := 1, j := 1, c := 2, twoK := 8 }, P := 29, k := 24 }], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec6_24 : FaceRec :=
  { s := 5161,
    a := [true, false, true, true, true, true, true, false, true, true, true, true, true, true, true, true, false, true, true, true, true, false, true, true, true, false, true, false, true],
    f := [[], [{ f := { a := 203, cp := 3, j := 0, c := 3, twoK := 4 }, P := 29, k := 1 }], [], [], [], [], [], [{ f := { a := 319, cp := 5, j := 0, c := 5, twoK := 4 }, P := 29, k := 7 }], [], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 29, j := 0, c := 29, twoK := 4 }, P := 29, k := 16 }], [], [], [], [], [{ f := { a := 3, cp := 29, j := 0, c := 29, twoK := 4 }, P := 29, k := 21 }], [], [], [], [{ f := { a := 15, cp := 29, j := 2, c := 116, twoK := 8 }, P := 29, k := 25 }], [], [{ f := { a := 87, cp := 1, j := 1, c := 2, twoK := 8 }, P := 29, k := 27 }], []] }

set_option maxRecDepth 400000 in
def rec6_25 : FaceRec :=
  { s := 5329,
    a := [true, true, false, false, true, true, false, false, false, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true],
    f := [[], [], [{ f := { a := 3, cp := 29, j := 0, c := 29, twoK := 4 }, P := 29, k := 2 }], [{ f := { a := 11, cp := 29, j := 0, c := 29, twoK := 4 }, P := 29, k := 3 }], [], [], [{ f := { a := 15, cp := 29, j := 0, c := 29, twoK := 4 }, P := 29, k := 6 }], [{ f := { a := 55, cp := 29, j := 0, c := 29, twoK := 4 }, P := 29, k := 7 }], [{ f := { a := 87, cp := 1, j := 1, c := 2, twoK := 8 }, P := 29, k := 8 }], [], [], [{ f := { a := 203, cp := 3, j := 0, c := 3, twoK := 4 }, P := 29, k := 11 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 29, j := 0, c := 29, twoK := 4 }, P := 29, k := 26 }], [], []] }

set_option maxRecDepth 400000 in
def rec6_26 : FaceRec :=
  { s := 5569,
    a := [true, true, true, false, true, true, true, true, false, false, true, true, false, true, false, true, true, true, true, true, true, false, true, true, true, true, true, true, true],
    f := [[], [], [], [{ f := { a := 3, cp := 29, j := 0, c := 29, twoK := 4 }, P := 29, k := 3 }], [], [], [], [], [{ f := { a := 3, cp := 29, j := 0, c := 29, twoK := 4 }, P := 29, k := 8 }], [{ f := { a := 11, cp := 145, j := 0, c := 145, twoK := 4 }, P := 29, k := 9 }], [], [], [{ f := { a := 15, cp := 29, j := 0, c := 29, twoK := 4 }, P := 29, k := 12 }], [], [{ f := { a := 87, cp := 1, j := 1, c := 2, twoK := 8 }, P := 29, k := 14 }], [], [], [], [], [], [], [{ f := { a := 87, cp := 7, j := 1, c := 14, twoK := 8 }, P := 29, k := 21 }], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec6_27 : FaceRec :=
  { s := 6001,
    a := [true, true, true, true, true, true, true, true, false, true, true, true, true, false, true, true, true, false, true, false, true, true, false, true, true, false, true, true, true],
    f := [[], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 29, j := 0, c := 29, twoK := 4 }, P := 29, k := 8 }], [], [], [], [], [{ f := { a := 3, cp := 29, j := 0, c := 29, twoK := 4 }, P := 29, k := 13 }], [], [], [], [{ f := { a := 15, cp := 29, j := 2, c := 116, twoK := 8 }, P := 29, k := 17 }], [], [{ f := { a := 87, cp := 1, j := 1, c := 2, twoK := 8 }, P := 29, k := 19 }], [], [], [{ f := { a := 203, cp := 3, j := 0, c := 3, twoK := 4 }, P := 29, k := 22 }], [], [], [{ f := { a := 319, cp := 1, j := 2, c := 4, twoK := 8 }, P := 29, k := 25 }], [], [], []] }

set_option maxRecDepth 400000 in
def rec6_28 : FaceRec :=
  { s := 6169,
    a := [false, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, false, false, true, true, false, true],
    f := [[{ f := { a := 87, cp := 1, j := 1, c := 2, twoK := 8 }, P := 29, k := 0 }], [], [], [{ f := { a := 203, cp := 3, j := 0, c := 3, twoK := 4 }, P := 29, k := 3 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 29, j := 0, c := 29, twoK := 4 }, P := 29, k := 18 }], [], [], [], [], [{ f := { a := 3, cp := 29, j := 0, c := 29, twoK := 4 }, P := 29, k := 23 }], [{ f := { a := 11, cp := 435, j := 0, c := 435, twoK := 4 }, P := 29, k := 24 }], [], [], [{ f := { a := 15, cp := 29, j := 0, c := 29, twoK := 4 }, P := 29, k := 27 }], []] }

set_option maxRecDepth 400000 in
def rec6_29 : FaceRec :=
  { s := 6241,
    a := [true, true, true, false, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, false, false, true, true, false, true, false, true, true, true],
    f := [[], [], [], [{ f := { a := 87, cp := 7, j := 1, c := 14, twoK := 8 }, P := 29, k := 3 }], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 29, j := 0, c := 29, twoK := 4 }, P := 29, k := 14 }], [], [], [], [], [{ f := { a := 3, cp := 29, j := 0, c := 29, twoK := 4 }, P := 29, k := 19 }], [{ f := { a := 11, cp := 87, j := 0, c := 87, twoK := 4 }, P := 29, k := 20 }], [], [], [{ f := { a := 15, cp := 29, j := 2, c := 116, twoK := 8 }, P := 29, k := 23 }], [], [{ f := { a := 87, cp := 1, j := 1, c := 2, twoK := 8 }, P := 29, k := 25 }], [], [], []] }

set_option maxRecDepth 400000 in
def rec6_30 : FaceRec :=
  { s := 6889,
    a := [true, true, true, true, true, true, true, false, true, true, true, true, false, false, true, true, false, true, false, true, true, true, true, true, true, true, true, true, true],
    f := [[], [], [], [], [], [], [], [{ f := { a := 3, cp := 29, j := 0, c := 29, twoK := 4 }, P := 29, k := 7 }], [], [], [], [], [{ f := { a := 3, cp := 29, j := 0, c := 29, twoK := 4 }, P := 29, k := 12 }], [{ f := { a := 11, cp := 145, j := 0, c := 145, twoK := 4 }, P := 29, k := 13 }], [], [], [{ f := { a := 15, cp := 29, j := 0, c := 29, twoK := 4 }, P := 29, k := 16 }], [], [{ f := { a := 87, cp := 1, j := 1, c := 2, twoK := 8 }, P := 29, k := 18 }], [], [], [], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec6_31 : FaceRec :=
  { s := 7561,
    a := [false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, false, false, true, true, false, false],
    f := [[{ f := { a := 87, cp := 1, j := 1, c := 2, twoK := 8 }, P := 29, k := 0 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 29, j := 0, c := 29, twoK := 4 }, P := 29, k := 18 }], [], [], [], [], [{ f := { a := 3, cp := 29, j := 0, c := 29, twoK := 4 }, P := 29, k := 23 }], [{ f := { a := 11, cp := 87, j := 0, c := 87, twoK := 4 }, P := 29, k := 24 }], [], [], [{ f := { a := 15, cp := 29, j := 2, c := 116, twoK := 8 }, P := 29, k := 27 }], [{ f := { a := 55, cp := 203, j := 1, c := 406, twoK := 8 }, P := 29, k := 28 }]] }

set_option maxRecDepth 400000 in
def rec6_32 : FaceRec :=
  { s := 7681,
    a := [true, false, true, false, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, false, true, true],
    f := [[], [{ f := { a := 15, cp := 29, j := 2, c := 116, twoK := 8 }, P := 29, k := 1 }], [], [{ f := { a := 87, cp := 1, j := 1, c := 2, twoK := 8 }, P := 29, k := 3 }], [], [], [{ f := { a := 203, cp := 3, j := 0, c := 3, twoK := 4 }, P := 29, k := 6 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 29, j := 0, c := 29, twoK := 4 }, P := 29, k := 21 }], [], [], [], [], [{ f := { a := 3, cp := 29, j := 0, c := 29, twoK := 4 }, P := 29, k := 26 }], [], []] }

set_option maxRecDepth 400000 in
def rec6_33 : FaceRec :=
  { s := 7921,
    a := [true, true, false, false, true, true, true, false, true, false, true, true, true, true, true, true, false, true, true, false, true, true, true, true, true, true, true, false, false],
    f := [[], [], [{ f := { a := 87, cp := 77, j := 0, c := 77, twoK := 4 }, P := 29, k := 2 }], [{ f := { a := 3, cp := 29, j := 0, c := 29, twoK := 4 }, P := 29, k := 3 }], [], [], [], [{ f := { a := 15, cp := 29, j := 2, c := 116, twoK := 8 }, P := 29, k := 7 }], [], [{ f := { a := 87, cp := 1, j := 1, c := 2, twoK := 8 }, P := 29, k := 9 }], [], [], [], [], [], [], [{ f := { a := 87, cp := 7, j := 1, c := 14, twoK := 8 }, P := 29, k := 16 }], [], [], [{ f := { a := 87, cp := 11, j := 2, c := 44, twoK := 8 }, P := 29, k := 19 }], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 29, j := 0, c := 29, twoK := 4 }, P := 29, k := 27 }], [{ f := { a := 87, cp := 77, j := 2, c := 308, twoK := 8 }, P := 29, k := 28 }]] }

set_option maxRecDepth 400000 in
def rec6_34 : FaceRec :=
  { s := 8089,
    a := [true, true, true, true, true, true, true, true, false, true, true, true, true, false, false, true, true, false, true, false, true, true, true, true, true, true, false, true, true],
    f := [[], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 29, j := 0, c := 29, twoK := 4 }, P := 29, k := 8 }], [], [], [], [], [{ f := { a := 3, cp := 29, j := 0, c := 29, twoK := 4 }, P := 29, k := 13 }], [{ f := { a := 11, cp := 87, j := 0, c := 87, twoK := 4 }, P := 29, k := 14 }], [], [], [{ f := { a := 15, cp := 29, j := 0, c := 29, twoK := 4 }, P := 29, k := 17 }], [], [{ f := { a := 87, cp := 1, j := 1, c := 2, twoK := 8 }, P := 29, k := 19 }], [], [], [], [], [], [], [{ f := { a := 87, cp := 7, j := 1, c := 14, twoK := 8 }, P := 29, k := 26 }], [], []] }

set_option maxRecDepth 400000 in
def rec6_35 : FaceRec :=
  { s := 8761,
    a := [true, false, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, false, false, true, true, false],
    f := [[], [{ f := { a := 87, cp := 1, j := 1, c := 2, twoK := 8 }, P := 29, k := 1 }], [], [], [], [], [], [], [{ f := { a := 87, cp := 7, j := 1, c := 14, twoK := 8 }, P := 29, k := 8 }], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 29, j := 0, c := 29, twoK := 4 }, P := 29, k := 19 }], [], [], [], [], [{ f := { a := 3, cp := 29, j := 0, c := 29, twoK := 4 }, P := 29, k := 24 }], [{ f := { a := 11, cp := 29, j := 0, c := 29, twoK := 4 }, P := 29, k := 25 }], [], [], [{ f := { a := 15, cp := 29, j := 2, c := 116, twoK := 8 }, P := 29, k := 28 }]] }

/-- The thirty six records of the prime 29. -/
def data6 : List FaceRec :=
  [rec6_0, rec6_1, rec6_2, rec6_3, rec6_4, rec6_5, rec6_6, rec6_7, rec6_8, rec6_9, rec6_10, rec6_11, rec6_12, rec6_13, rec6_14, rec6_15, rec6_16, rec6_17, rec6_18, rec6_19, rec6_20, rec6_21, rec6_22, rec6_23, rec6_24, rec6_25, rec6_26, rec6_27, rec6_28, rec6_29, rec6_30, rec6_31, rec6_32, rec6_33, rec6_34, rec6_35]

/-- The modulus of stage 6: 9240 * 2800733. -/
def M6 : Nat := 9240 * 2800733

-- Every base class has a record.
set_option maxRecDepth 400000 in
theorem data6_classes : ∀ s ∈ residualClasses, ∃ e ∈ data6, e.s = s := by
  decide

-- Every residue that is not allowed stores a progression with period 29 and
-- offset the residue.
set_option maxRecDepth 400000 in
theorem data6_cells : ∀ e ∈ data6, ∀ t < 29, e.a.getD t false = false →
    ∃ g, g ∈ e.f.getD t ([] : List Nine.Stage4Data.Prog4) ∧ g.P = 29 ∧ g.k = t := by
  decide

-- The facts of every stored face progression.
set_option maxRecDepth 400000 in
theorem data6_facts : ∀ e ∈ data6, ∀ c ∈ e.f, ∀ g ∈ c, FaceFacts 29 e.s g := by
  decide

-- The tables hold 835 allowed residues and the records store 209
-- face progressions.
set_option maxRecDepth 400000 in
theorem counts6 :
    (data6.flatMap (fun e => e.a)).count true = 835 ∧
      (data6.flatMap (fun e => e.f.flatMap id)).length = 209 := by
  decide

/-- An integer is undecided after stage 6 when it is undecided after stage
    5 and the residue of its index modulo 29 is allowed. -/
def Residual6 (n : Nat) : Prop :=
  Residual5 n ∧ InFaceTables data6 29 M6 n = true

/-- The cover of stage 6. -/
theorem reduce6 (n : Nat) (hn : 2 ≤ n) (h : ¬ Residual6 n) : Solvable n :=
  face_stage Residual5 reduce5 29 2800733 M6 (by decide) (by decide) (by decide) (by decide)
    data6 data6_classes data6_cells data6_facts n hn h

/-- A least counterexample is undecided after stage 6. -/
theorem least6 (n : Nat) (hn : 2 ≤ n) (h : ¬ Solvable n) (_hmin : ∀ m, 2 ≤ m → m < n → Solvable m) :
    Residual6 n :=
  Classical.byContradiction (fun hc => h (reduce6 n hn hc))

#print axioms data6_classes
#print axioms data6_cells
#print axioms data6_facts
#print axioms counts6
#print axioms reduce6
#print axioms least6

end Nine.Stage6
