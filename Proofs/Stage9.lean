import Proofs.Stage8

/- Stage 9: the prime 41 by faces (Proofs/Faces.lean).

   The records store 212 face progressions and the tables hold 1264
   allowed residues modulo 41. An integer is undecided after stage 9 when it
   is undecided after stage 8 and the residue of its index modulo 41 is
   allowed for its base class. Every integer at least two that is not undecided
   after stage 9 is solvable, and a least counterexample is undecided after
   stage 9. Every statement is unconditional. -/
namespace Nine.Stage9
open Nine.Fractions Nine.Straus Nine.Cover Nine.Faces Nine.Stage4Data Nine.Stage8

-- The thirty six records of the prime 41.
set_option maxRecDepth 400000 in
def rec9_0 : FaceRec :=
  { s := 1,
    a := [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, false, true, false, true, true, false, true, true, false, true, false],
    f := [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 15, cp := 41, j := 0, c := 41, twoK := 4 }, P := 41, k := 29 }], [{ f := { a := 3, cp := 41, j := 0, c := 41, twoK := 4 }, P := 41, k := 30 }], [], [{ f := { a := 11, cp := 41, j := 0, c := 41, twoK := 4 }, P := 41, k := 32 }], [], [], [{ f := { a := 7, cp := 41, j := 1, c := 82, twoK := 8 }, P := 41, k := 35 }], [], [], [{ f := { a := 3, cp := 41, j := 0, c := 41, twoK := 4 }, P := 41, k := 38 }], [], [{ f := { a := 55, cp := 41, j := 0, c := 41, twoK := 4 }, P := 41, k := 40 }]] }

set_option maxRecDepth 400000 in
def rec9_1 : FaceRec :=
  { s := 169,
    a := [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, false, true, false, true, true, false, true, true, false, true, false, true, true, true],
    f := [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 15, cp := 41, j := 2, c := 164, twoK := 8 }, P := 41, k := 26 }], [{ f := { a := 3, cp := 41, j := 0, c := 41, twoK := 4 }, P := 41, k := 27 }], [], [{ f := { a := 11, cp := 615, j := 0, c := 615, twoK := 4 }, P := 41, k := 29 }], [], [], [{ f := { a := 7, cp := 41, j := 1, c := 82, twoK := 8 }, P := 41, k := 32 }], [], [], [{ f := { a := 3, cp := 41, j := 0, c := 41, twoK := 4 }, P := 41, k := 35 }], [], [{ f := { a := 55, cp := 41, j := 2, c := 164, twoK := 8 }, P := 41, k := 37 }], [], [], []] }

set_option maxRecDepth 400000 in
def rec9_2 : FaceRec :=
  { s := 289,
    a := [true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, false, false, true, false, true, true, false, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true],
    f := [[], [], [], [], [], [], [], [], [], [], [{ f := { a := 287, cp := 3, j := 0, c := 3, twoK := 4 }, P := 41, k := 10 }], [], [], [], [], [], [], [], [{ f := { a := 15, cp := 41, j := 2, c := 164, twoK := 8 }, P := 41, k := 18 }], [{ f := { a := 3, cp := 41, j := 0, c := 41, twoK := 4 }, P := 41, k := 19 }], [], [{ f := { a := 11, cp := 123, j := 0, c := 123, twoK := 4 }, P := 41, k := 21 }], [], [], [{ f := { a := 7, cp := 41, j := 2, c := 164, twoK := 8 }, P := 41, k := 24 }], [], [], [{ f := { a := 3, cp := 41, j := 0, c := 41, twoK := 4 }, P := 41, k := 27 }], [], [], [], [], [], [], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec9_3 : FaceRec :=
  { s := 361,
    a := [true, true, true, true, true, false, false, true, true, true, true, false, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, false, true, true, true, true, true, true, true, true, true],
    f := [[], [], [], [], [], [{ f := { a := 15, cp := 41, j := 0, c := 41, twoK := 4 }, P := 41, k := 5 }], [{ f := { a := 3, cp := 41, j := 0, c := 41, twoK := 4 }, P := 41, k := 6 }], [], [], [], [], [{ f := { a := 7, cp := 41, j := 0, c := 41, twoK := 4 }, P := 41, k := 11 }], [], [], [{ f := { a := 3, cp := 41, j := 0, c := 41, twoK := 4 }, P := 41, k := 14 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 287, cp := 3, j := 1, c := 6, twoK := 8 }, P := 41, k := 29 }], [], [{ f := { a := 35, cp := 41, j := 0, c := 41, twoK := 4 }, P := 41, k := 31 }], [], [], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec9_4 : FaceRec :=
  { s := 529,
    a := [true, true, false, false, false, false, true, true, false, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, false, true, true, true, true, true],
    f := [[], [], [{ f := { a := 15, cp := 41, j := 2, c := 164, twoK := 8 }, P := 41, k := 2 }], [{ f := { a := 3, cp := 41, j := 0, c := 41, twoK := 4 }, P := 41, k := 3 }], [{ f := { a := 231, cp := 41, j := 0, c := 41, twoK := 4 }, P := 41, k := 4 }], [{ f := { a := 11, cp := 41, j := 0, c := 41, twoK := 4 }, P := 41, k := 5 }], [], [], [{ f := { a := 7, cp := 41, j := 0, c := 41, twoK := 4 }, P := 41, k := 8 }], [], [], [{ f := { a := 3, cp := 41, j := 0, c := 41, twoK := 4 }, P := 41, k := 11 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 287, cp := 3, j := 1, c := 6, twoK := 8 }, P := 41, k := 26 }], [], [], [], [], [], [], [], [], [{ f := { a := 615, cp := 11, j := 2, c := 44, twoK := 8 }, P := 41, k := 35 }], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec9_5 : FaceRec :=
  { s := 841,
    a := [true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, false, true, true, true, true, false, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true],
    f := [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 15, cp := 41, j := 0, c := 41, twoK := 4 }, P := 41, k := 14 }], [{ f := { a := 3, cp := 41, j := 0, c := 41, twoK := 4 }, P := 41, k := 15 }], [], [], [], [], [{ f := { a := 7, cp := 41, j := 1, c := 82, twoK := 8 }, P := 41, k := 20 }], [], [], [{ f := { a := 3, cp := 41, j := 0, c := 41, twoK := 4 }, P := 41, k := 23 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec9_6 : FaceRec :=
  { s := 961,
    a := [true, true, true, true, true, true, false, false, false, true, true, true, false, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true],
    f := [[], [], [], [], [], [], [{ f := { a := 15, cp := 41, j := 0, c := 41, twoK := 4 }, P := 41, k := 6 }], [{ f := { a := 3, cp := 41, j := 0, c := 41, twoK := 4 }, P := 41, k := 7 }], [{ f := { a := 231, cp := 41, j := 2, c := 164, twoK := 8 }, P := 41, k := 8 }], [], [], [], [{ f := { a := 7, cp := 41, j := 2, c := 164, twoK := 8 }, P := 41, k := 12 }], [], [], [{ f := { a := 3, cp := 41, j := 0, c := 41, twoK := 4 }, P := 41, k := 15 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 287, cp := 3, j := 0, c := 3, twoK := 4 }, P := 41, k := 39 }], []] }

set_option maxRecDepth 400000 in
def rec9_7 : FaceRec :=
  { s := 1201,
    a := [true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, false, true, true, true, true, false, true, true, false],
    f := [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 287, cp := 3, j := 1, c := 6, twoK := 8 }, P := 41, k := 14 }], [], [{ f := { a := 35, cp := 41, j := 0, c := 41, twoK := 4 }, P := 41, k := 16 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 15, cp := 41, j := 0, c := 41, twoK := 4 }, P := 41, k := 31 }], [{ f := { a := 3, cp := 41, j := 0, c := 41, twoK := 4 }, P := 41, k := 32 }], [], [], [], [], [{ f := { a := 7, cp := 41, j := 0, c := 41, twoK := 4 }, P := 41, k := 37 }], [], [], [{ f := { a := 3, cp := 41, j := 0, c := 41, twoK := 4 }, P := 41, k := 40 }]] }

set_option maxRecDepth 400000 in
def rec9_8 : FaceRec :=
  { s := 1369,
    a := [true, true, true, true, true, true, true, true, false, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, false, true, false, true, true, false, true, true, false, true, true, true],
    f := [[], [], [], [], [], [], [], [], [{ f := { a := 451, cp := 7, j := 0, c := 7, twoK := 4 }, P := 41, k := 8 }], [], [], [{ f := { a := 287, cp := 3, j := 1, c := 6, twoK := 8 }, P := 41, k := 11 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 15, cp := 41, j := 2, c := 164, twoK := 8 }, P := 41, k := 28 }], [{ f := { a := 3, cp := 41, j := 0, c := 41, twoK := 4 }, P := 41, k := 29 }], [], [{ f := { a := 11, cp := 205, j := 0, c := 205, twoK := 4 }, P := 41, k := 31 }], [], [], [{ f := { a := 7, cp := 41, j := 0, c := 41, twoK := 4 }, P := 41, k := 34 }], [], [], [{ f := { a := 3, cp := 41, j := 0, c := 41, twoK := 4 }, P := 41, k := 37 }], [], [], []] }

set_option maxRecDepth 400000 in
def rec9_9 : FaceRec :=
  { s := 1681,
    a := [false, true, true, true, true, false, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false],
    f := [[{ f := { a := 3, cp := 41, j := 0, c := 41, twoK := 4 }, P := 41, k := 0 }], [], [], [], [], [{ f := { a := 7, cp := 41, j := 1, c := 82, twoK := 8 }, P := 41, k := 5 }], [], [], [{ f := { a := 3, cp := 41, j := 0, c := 41, twoK := 4 }, P := 41, k := 8 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 2255, cp := 3, j := 1, c := 6, twoK := 8 }, P := 41, k := 23 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 15, cp := 41, j := 0, c := 41, twoK := 4 }, P := 41, k := 40 }]] }

set_option maxRecDepth 400000 in
def rec9_10 : FaceRec :=
  { s := 1849,
    a := [true, true, false, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, false, false, true, false],
    f := [[], [], [{ f := { a := 7, cp := 41, j := 1, c := 82, twoK := 8 }, P := 41, k := 2 }], [], [], [{ f := { a := 3, cp := 41, j := 0, c := 41, twoK := 4 }, P := 41, k := 5 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 615, cp := 11, j := 2, c := 44, twoK := 8 }, P := 41, k := 29 }], [], [], [], [], [], [], [], [{ f := { a := 15, cp := 41, j := 2, c := 164, twoK := 8 }, P := 41, k := 37 }], [{ f := { a := 3, cp := 41, j := 0, c := 41, twoK := 4 }, P := 41, k := 38 }], [], [{ f := { a := 11, cp := 41, j := 0, c := 41, twoK := 4 }, P := 41, k := 40 }]] }

set_option maxRecDepth 400000 in
def rec9_11 : FaceRec :=
  { s := 2041,
    a := [true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, false, true, true, true, true, false, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false],
    f := [[], [{ f := { a := 35, cp := 41, j := 0, c := 41, twoK := 4 }, P := 41, k := 1 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 15, cp := 41, j := 0, c := 41, twoK := 4 }, P := 41, k := 16 }], [{ f := { a := 3, cp := 41, j := 0, c := 41, twoK := 4 }, P := 41, k := 17 }], [], [], [], [], [{ f := { a := 7, cp := 41, j := 0, c := 41, twoK := 4 }, P := 41, k := 22 }], [], [], [{ f := { a := 3, cp := 41, j := 0, c := 41, twoK := 4 }, P := 41, k := 25 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 287, cp := 3, j := 1, c := 6, twoK := 8 }, P := 41, k := 40 }]] }

set_option maxRecDepth 400000 in
def rec9_12 : FaceRec :=
  { s := 2209,
    a := [true, true, true, true, true, true, true, true, true, true, true, true, true, false, false, true, true, true, true, false, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true],
    f := [[], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 15, cp := 41, j := 2, c := 164, twoK := 8 }, P := 41, k := 13 }], [{ f := { a := 3, cp := 41, j := 0, c := 41, twoK := 4 }, P := 41, k := 14 }], [], [], [], [], [{ f := { a := 7, cp := 41, j := 0, c := 41, twoK := 4 }, P := 41, k := 19 }], [], [], [{ f := { a := 3, cp := 41, j := 0, c := 41, twoK := 4 }, P := 41, k := 22 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 287, cp := 3, j := 1, c := 6, twoK := 8 }, P := 41, k := 37 }], [], [], []] }

set_option maxRecDepth 400000 in
def rec9_13 : FaceRec :=
  { s := 2521,
    a := [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, false, true, true, true, true, false, true, true, false, true, true, true, true, true, true],
    f := [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 15, cp := 41, j := 0, c := 41, twoK := 4 }, P := 41, k := 25 }], [{ f := { a := 3, cp := 41, j := 0, c := 41, twoK := 4 }, P := 41, k := 26 }], [], [], [], [], [{ f := { a := 7, cp := 41, j := 1, c := 82, twoK := 8 }, P := 41, k := 31 }], [], [], [{ f := { a := 3, cp := 41, j := 0, c := 41, twoK := 4 }, P := 41, k := 34 }], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec9_14 : FaceRec :=
  { s := 2641,
    a := [true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, false, false, true, false, true, true, false, true, true, false, true, false, true, true, true, true, true, true, true, true, true, true, true, true],
    f := [[], [], [], [], [], [], [], [], [], [{ f := { a := 287, cp := 3, j := 0, c := 3, twoK := 4 }, P := 41, k := 9 }], [], [], [], [], [], [], [], [{ f := { a := 15, cp := 41, j := 0, c := 41, twoK := 4 }, P := 41, k := 17 }], [{ f := { a := 3, cp := 41, j := 0, c := 41, twoK := 4 }, P := 41, k := 18 }], [], [{ f := { a := 11, cp := 41, j := 0, c := 41, twoK := 4 }, P := 41, k := 20 }], [], [], [{ f := { a := 7, cp := 41, j := 2, c := 164, twoK := 8 }, P := 41, k := 23 }], [], [], [{ f := { a := 3, cp := 41, j := 0, c := 41, twoK := 4 }, P := 41, k := 26 }], [], [{ f := { a := 55, cp := 41, j := 0, c := 41, twoK := 4 }, P := 41, k := 28 }], [], [], [], [], [], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec9_15 : FaceRec :=
  { s := 2689,
    a := [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, false, true, false, true, true, false, true, true, false, true, true, true, true, true, true, true, true, true],
    f := [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 15, cp := 41, j := 2, c := 164, twoK := 8 }, P := 41, k := 22 }], [{ f := { a := 3, cp := 41, j := 0, c := 41, twoK := 4 }, P := 41, k := 23 }], [], [{ f := { a := 11, cp := 205, j := 0, c := 205, twoK := 4 }, P := 41, k := 25 }], [], [], [{ f := { a := 7, cp := 41, j := 1, c := 82, twoK := 8 }, P := 41, k := 28 }], [], [], [{ f := { a := 3, cp := 41, j := 0, c := 41, twoK := 4 }, P := 41, k := 31 }], [], [], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec9_16 : FaceRec :=
  { s := 2809,
    a := [true, true, true, true, true, true, false, true, true, true, true, true, true, true, false, false, false, false, true, true, false, true, true, false, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true],
    f := [[], [], [], [], [], [], [{ f := { a := 287, cp := 3, j := 0, c := 3, twoK := 4 }, P := 41, k := 6 }], [], [], [], [], [], [], [], [{ f := { a := 15, cp := 41, j := 2, c := 164, twoK := 8 }, P := 41, k := 14 }], [{ f := { a := 3, cp := 41, j := 0, c := 41, twoK := 4 }, P := 41, k := 15 }], [{ f := { a := 231, cp := 41, j := 2, c := 164, twoK := 8 }, P := 41, k := 16 }], [{ f := { a := 11, cp := 615, j := 0, c := 615, twoK := 4 }, P := 41, k := 17 }], [], [], [{ f := { a := 7, cp := 41, j := 2, c := 164, twoK := 8 }, P := 41, k := 20 }], [], [], [{ f := { a := 3, cp := 41, j := 0, c := 41, twoK := 4 }, P := 41, k := 23 }], [], [{ f := { a := 55, cp := 41, j := 2, c := 164, twoK := 8 }, P := 41, k := 25 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec9_17 : FaceRec :=
  { s := 3361,
    a := [true, true, true, true, true, true, true, true, true, true, false, false, true, true, true, true, false, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true],
    f := [[], [], [], [], [], [], [], [], [], [], [{ f := { a := 15, cp := 41, j := 0, c := 41, twoK := 4 }, P := 41, k := 10 }], [{ f := { a := 3, cp := 41, j := 0, c := 41, twoK := 4 }, P := 41, k := 11 }], [], [], [], [], [{ f := { a := 7, cp := 41, j := 1, c := 82, twoK := 8 }, P := 41, k := 16 }], [], [], [{ f := { a := 3, cp := 41, j := 0, c := 41, twoK := 4 }, P := 41, k := 19 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec9_18 : FaceRec :=
  { s := 3481,
    a := [true, true, false, false, true, true, true, true, false, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true],
    f := [[], [], [{ f := { a := 15, cp := 41, j := 0, c := 41, twoK := 4 }, P := 41, k := 2 }], [{ f := { a := 3, cp := 41, j := 0, c := 41, twoK := 4 }, P := 41, k := 3 }], [], [], [], [], [{ f := { a := 7, cp := 41, j := 2, c := 164, twoK := 8 }, P := 41, k := 8 }], [], [], [{ f := { a := 3, cp := 41, j := 0, c := 41, twoK := 4 }, P := 41, k := 11 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 287, cp := 3, j := 0, c := 3, twoK := 4 }, P := 41, k := 35 }], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec9_19 : FaceRec :=
  { s := 3529,
    a := [true, true, true, true, true, true, true, false, false, true, true, true, true, false, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true],
    f := [[], [], [], [], [], [], [], [{ f := { a := 15, cp := 41, j := 2, c := 164, twoK := 8 }, P := 41, k := 7 }], [{ f := { a := 3, cp := 41, j := 0, c := 41, twoK := 4 }, P := 41, k := 8 }], [], [], [], [], [{ f := { a := 7, cp := 41, j := 1, c := 82, twoK := 8 }, P := 41, k := 13 }], [], [], [{ f := { a := 3, cp := 41, j := 0, c := 41, twoK := 4 }, P := 41, k := 16 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec9_20 : FaceRec :=
  { s := 3721,
    a := [true, true, true, true, true, true, true, true, true, true, false, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, false, true, false, true, true, false, true, true, false, true, true, true, true],
    f := [[], [], [], [], [], [], [], [], [], [], [{ f := { a := 287, cp := 3, j := 1, c := 6, twoK := 8 }, P := 41, k := 10 }], [], [{ f := { a := 35, cp := 41, j := 0, c := 41, twoK := 4 }, P := 41, k := 12 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 15, cp := 41, j := 0, c := 41, twoK := 4 }, P := 41, k := 27 }], [{ f := { a := 3, cp := 41, j := 0, c := 41, twoK := 4 }, P := 41, k := 28 }], [], [{ f := { a := 11, cp := 123, j := 0, c := 123, twoK := 4 }, P := 41, k := 30 }], [], [], [{ f := { a := 7, cp := 41, j := 0, c := 41, twoK := 4 }, P := 41, k := 33 }], [], [], [{ f := { a := 3, cp := 41, j := 0, c := 41, twoK := 4 }, P := 41, k := 36 }], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec9_21 : FaceRec :=
  { s := 4321,
    a := [true, true, true, true, true, true, true, true, true, true, true, false, true, false, true, true, true, true, true, true, false, true, true, true, true, true, true, true, false, false, true, true, true, true, false, true, true, false, true, true, true],
    f := [[], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 2255, cp := 3, j := 1, c := 6, twoK := 8 }, P := 41, k := 11 }], [], [{ f := { a := 35, cp := 451, j := 0, c := 451, twoK := 4 }, P := 41, k := 13 }], [], [], [], [], [], [], [{ f := { a := 287, cp := 3, j := 0, c := 3, twoK := 4 }, P := 41, k := 20 }], [], [], [], [], [], [], [], [{ f := { a := 15, cp := 41, j := 0, c := 41, twoK := 4 }, P := 41, k := 28 }], [{ f := { a := 3, cp := 41, j := 0, c := 41, twoK := 4 }, P := 41, k := 29 }], [], [], [], [], [{ f := { a := 7, cp := 41, j := 2, c := 164, twoK := 8 }, P := 41, k := 34 }], [], [], [{ f := { a := 3, cp := 41, j := 0, c := 41, twoK := 4 }, P := 41, k := 37 }], [], [], []] }

set_option maxRecDepth 400000 in
def rec9_22 : FaceRec :=
  { s := 4489,
    a := [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, false, false, true, false, true, true, false, true, true, false, true, true, true, true, true, true],
    f := [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 287, cp := 3, j := 0, c := 3, twoK := 4 }, P := 41, k := 17 }], [], [], [], [], [], [], [], [{ f := { a := 15, cp := 41, j := 2, c := 164, twoK := 8 }, P := 41, k := 25 }], [{ f := { a := 3, cp := 41, j := 0, c := 41, twoK := 4 }, P := 41, k := 26 }], [], [{ f := { a := 11, cp := 41, j := 0, c := 41, twoK := 4 }, P := 41, k := 28 }], [], [], [{ f := { a := 7, cp := 41, j := 2, c := 164, twoK := 8 }, P := 41, k := 31 }], [], [], [{ f := { a := 3, cp := 41, j := 0, c := 41, twoK := 4 }, P := 41, k := 34 }], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec9_23 : FaceRec :=
  { s := 5041,
    a := [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, false, true, false, true, true, false, true, true, false, true, true, true, true, true, true, true, true, true, true],
    f := [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 15, cp := 41, j := 0, c := 41, twoK := 4 }, P := 41, k := 21 }], [{ f := { a := 3, cp := 41, j := 0, c := 41, twoK := 4 }, P := 41, k := 22 }], [], [{ f := { a := 11, cp := 123, j := 0, c := 123, twoK := 4 }, P := 41, k := 24 }], [], [], [{ f := { a := 7, cp := 41, j := 1, c := 82, twoK := 8 }, P := 41, k := 27 }], [], [], [{ f := { a := 3, cp := 41, j := 0, c := 41, twoK := 4 }, P := 41, k := 30 }], [], [], [], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec9_24 : FaceRec :=
  { s := 5161,
    a := [true, true, true, true, true, false, true, true, true, true, true, true, true, false, false, true, true, true, true, false, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true],
    f := [[], [], [], [], [], [{ f := { a := 287, cp := 3, j := 0, c := 3, twoK := 4 }, P := 41, k := 5 }], [], [], [], [], [], [], [], [{ f := { a := 15, cp := 41, j := 0, c := 41, twoK := 4 }, P := 41, k := 13 }], [{ f := { a := 3, cp := 41, j := 0, c := 41, twoK := 4 }, P := 41, k := 14 }], [], [], [], [], [{ f := { a := 7, cp := 41, j := 2, c := 164, twoK := 8 }, P := 41, k := 19 }], [], [], [{ f := { a := 3, cp := 41, j := 0, c := 41, twoK := 4 }, P := 41, k := 22 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec9_25 : FaceRec :=
  { s := 5329,
    a := [true, true, false, true, true, true, true, true, true, true, false, false, true, false, true, true, false, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true],
    f := [[], [], [{ f := { a := 287, cp := 3, j := 0, c := 3, twoK := 4 }, P := 41, k := 2 }], [], [], [], [], [], [], [], [{ f := { a := 15, cp := 41, j := 2, c := 164, twoK := 8 }, P := 41, k := 10 }], [{ f := { a := 3, cp := 41, j := 0, c := 41, twoK := 4 }, P := 41, k := 11 }], [], [{ f := { a := 11, cp := 205, j := 0, c := 205, twoK := 4 }, P := 41, k := 13 }], [], [], [{ f := { a := 7, cp := 41, j := 2, c := 164, twoK := 8 }, P := 41, k := 16 }], [], [], [{ f := { a := 3, cp := 41, j := 0, c := 41, twoK := 4 }, P := 41, k := 19 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec9_26 : FaceRec :=
  { s := 5569,
    a := [false, true, true, false, true, true, true, true, true, true, true, true, true, false, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, false, true, false, true, true],
    f := [[{ f := { a := 7, cp := 41, j := 0, c := 41, twoK := 4 }, P := 41, k := 0 }], [], [], [{ f := { a := 3, cp := 41, j := 0, c := 41, twoK := 4 }, P := 41, k := 3 }], [], [], [], [], [], [], [], [], [], [{ f := { a := 451, cp := 35, j := 0, c := 35, twoK := 4 }, P := 41, k := 13 }], [], [], [], [], [{ f := { a := 287, cp := 3, j := 1, c := 6, twoK := 8 }, P := 41, k := 18 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 15, cp := 41, j := 2, c := 164, twoK := 8 }, P := 41, k := 35 }], [{ f := { a := 3, cp := 41, j := 0, c := 41, twoK := 4 }, P := 41, k := 36 }], [], [{ f := { a := 11, cp := 123, j := 0, c := 123, twoK := 4 }, P := 41, k := 38 }], [], []] }

set_option maxRecDepth 400000 in
def rec9_27 : FaceRec :=
  { s := 6001,
    a := [true, true, true, true, false, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, false, false],
    f := [[], [], [], [], [{ f := { a := 7, cp := 41, j := 2, c := 164, twoK := 8 }, P := 41, k := 4 }], [], [], [{ f := { a := 3, cp := 41, j := 0, c := 41, twoK := 4 }, P := 41, k := 7 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 287, cp := 3, j := 0, c := 3, twoK := 4 }, P := 41, k := 31 }], [], [], [], [], [], [], [], [{ f := { a := 15, cp := 41, j := 0, c := 41, twoK := 4 }, P := 41, k := 39 }], [{ f := { a := 3, cp := 41, j := 0, c := 41, twoK := 4 }, P := 41, k := 40 }]] }

set_option maxRecDepth 400000 in
def rec9_28 : FaceRec :=
  { s := 6169,
    a := [true, false, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, false, false, true, true, true],
    f := [[], [{ f := { a := 7, cp := 41, j := 2, c := 164, twoK := 8 }, P := 41, k := 1 }], [], [], [{ f := { a := 3, cp := 41, j := 0, c := 41, twoK := 4 }, P := 41, k := 4 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 287, cp := 3, j := 0, c := 3, twoK := 4 }, P := 41, k := 28 }], [], [], [], [], [], [], [], [{ f := { a := 15, cp := 41, j := 2, c := 164, twoK := 8 }, P := 41, k := 36 }], [{ f := { a := 3, cp := 41, j := 0, c := 41, twoK := 4 }, P := 41, k := 37 }], [], [], []] }

set_option maxRecDepth 400000 in
def rec9_29 : FaceRec :=
  { s := 6241,
    a := [true, true, true, true, true, true, false, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, false, true, true, true, true, false, true, true, false, true, true, true, true, true, true, true, true],
    f := [[], [], [], [], [], [], [{ f := { a := 287, cp := 3, j := 1, c := 6, twoK := 8 }, P := 41, k := 6 }], [], [{ f := { a := 35, cp := 41, j := 0, c := 41, twoK := 4 }, P := 41, k := 8 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 15, cp := 41, j := 0, c := 41, twoK := 4 }, P := 41, k := 23 }], [{ f := { a := 3, cp := 41, j := 0, c := 41, twoK := 4 }, P := 41, k := 24 }], [], [], [], [], [{ f := { a := 7, cp := 41, j := 0, c := 41, twoK := 4 }, P := 41, k := 29 }], [], [], [{ f := { a := 3, cp := 41, j := 0, c := 41, twoK := 4 }, P := 41, k := 32 }], [], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec9_30 : FaceRec :=
  { s := 6889,
    a := [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, false, true, false, true, true, false, true, true, false, true, false],
    f := [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 15, cp := 41, j := 2, c := 164, twoK := 8 }, P := 41, k := 29 }], [{ f := { a := 3, cp := 41, j := 0, c := 41, twoK := 4 }, P := 41, k := 30 }], [], [{ f := { a := 11, cp := 123, j := 0, c := 123, twoK := 4 }, P := 41, k := 32 }], [], [], [{ f := { a := 7, cp := 41, j := 1, c := 82, twoK := 8 }, P := 41, k := 35 }], [], [], [{ f := { a := 3, cp := 41, j := 0, c := 41, twoK := 4 }, P := 41, k := 38 }], [], [{ f := { a := 55, cp := 287, j := 1, c := 574, twoK := 8 }, P := 41, k := 40 }]] }

set_option maxRecDepth 400000 in
def rec9_31 : FaceRec :=
  { s := 7561,
    a := [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, false, true, true, true, true, false, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true],
    f := [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 15, cp := 41, j := 0, c := 41, twoK := 4 }, P := 41, k := 17 }], [{ f := { a := 3, cp := 41, j := 0, c := 41, twoK := 4 }, P := 41, k := 18 }], [], [], [], [], [{ f := { a := 7, cp := 41, j := 1, c := 82, twoK := 8 }, P := 41, k := 23 }], [], [], [{ f := { a := 3, cp := 41, j := 0, c := 41, twoK := 4 }, P := 41, k := 26 }], [], [], [], [], [], [], [], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec9_32 : FaceRec :=
  { s := 7681,
    a := [true, false, true, true, true, true, true, true, true, false, false, true, false, true, true, false, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true],
    f := [[], [{ f := { a := 287, cp := 3, j := 0, c := 3, twoK := 4 }, P := 41, k := 1 }], [], [], [], [], [], [], [], [{ f := { a := 15, cp := 41, j := 0, c := 41, twoK := 4 }, P := 41, k := 9 }], [{ f := { a := 3, cp := 41, j := 0, c := 41, twoK := 4 }, P := 41, k := 10 }], [], [{ f := { a := 11, cp := 123, j := 0, c := 123, twoK := 4 }, P := 41, k := 12 }], [], [], [{ f := { a := 7, cp := 41, j := 2, c := 164, twoK := 8 }, P := 41, k := 15 }], [], [], [{ f := { a := 3, cp := 41, j := 0, c := 41, twoK := 4 }, P := 41, k := 18 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec9_33 : FaceRec :=
  { s := 7921,
    a := [true, true, false, true, false, true, true, true, true, true, true, true, true, true, true, true, true, false, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, false, false, false, true, true, false],
    f := [[], [], [{ f := { a := 3, cp := 41, j := 0, c := 41, twoK := 4 }, P := 41, k := 2 }], [], [{ f := { a := 55, cp := 41, j := 0, c := 41, twoK := 4 }, P := 41, k := 4 }], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 287, cp := 3, j := 1, c := 6, twoK := 8 }, P := 41, k := 17 }], [], [{ f := { a := 35, cp := 41, j := 0, c := 41, twoK := 4 }, P := 41, k := 19 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 15, cp := 41, j := 0, c := 41, twoK := 4 }, P := 41, k := 34 }], [{ f := { a := 3, cp := 41, j := 0, c := 41, twoK := 4 }, P := 41, k := 35 }], [{ f := { a := 231, cp := 41, j := 0, c := 41, twoK := 4 }, P := 41, k := 36 }], [{ f := { a := 11, cp := 41, j := 0, c := 41, twoK := 4 }, P := 41, k := 37 }], [], [], [{ f := { a := 7, cp := 41, j := 0, c := 41, twoK := 4 }, P := 41, k := 40 }]] }

set_option maxRecDepth 400000 in
def rec9_34 : FaceRec :=
  { s := 8089,
    a := [true, false, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, false, true, false, true, true, false, true, true, false],
    f := [[], [{ f := { a := 55, cp := 41, j := 2, c := 164, twoK := 8 }, P := 41, k := 1 }], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 287, cp := 3, j := 1, c := 6, twoK := 8 }, P := 41, k := 14 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 15, cp := 41, j := 2, c := 164, twoK := 8 }, P := 41, k := 31 }], [{ f := { a := 3, cp := 41, j := 0, c := 41, twoK := 4 }, P := 41, k := 32 }], [], [{ f := { a := 11, cp := 615, j := 0, c := 615, twoK := 4 }, P := 41, k := 34 }], [], [], [{ f := { a := 7, cp := 41, j := 0, c := 41, twoK := 4 }, P := 41, k := 37 }], [], [], [{ f := { a := 3, cp := 41, j := 0, c := 41, twoK := 4 }, P := 41, k := 40 }]] }

set_option maxRecDepth 400000 in
def rec9_35 : FaceRec :=
  { s := 8761,
    a := [true, true, false, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, false, true, true, true, true, false, true, true, false, true, true, true, true, true, true, true, true, true, true, true, false],
    f := [[], [], [{ f := { a := 287, cp := 3, j := 1, c := 6, twoK := 8 }, P := 41, k := 2 }], [], [{ f := { a := 35, cp := 41, j := 0, c := 41, twoK := 4 }, P := 41, k := 4 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 15, cp := 41, j := 0, c := 41, twoK := 4 }, P := 41, k := 19 }], [{ f := { a := 3, cp := 41, j := 0, c := 41, twoK := 4 }, P := 41, k := 20 }], [], [], [], [], [{ f := { a := 7, cp := 41, j := 0, c := 41, twoK := 4 }, P := 41, k := 25 }], [], [], [{ f := { a := 3, cp := 41, j := 0, c := 41, twoK := 4 }, P := 41, k := 28 }], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 451, cp := 7, j := 0, c := 7, twoK := 4 }, P := 41, k := 40 }]] }

/-- The thirty six records of the prime 41. -/
def data9 : List FaceRec :=
  [rec9_0, rec9_1, rec9_2, rec9_3, rec9_4, rec9_5, rec9_6, rec9_7, rec9_8, rec9_9, rec9_10, rec9_11, rec9_12, rec9_13, rec9_14, rec9_15, rec9_16, rec9_17, rec9_18, rec9_19, rec9_20, rec9_21, rec9_22, rec9_23, rec9_24, rec9_25, rec9_26, rec9_27, rec9_28, rec9_29, rec9_30, rec9_31, rec9_32, rec9_33, rec9_34, rec9_35]

/-- The modulus of stage 9: 9240 * 131710070791. -/
def M9 : Nat := 9240 * 131710070791

-- Every base class has a record.
set_option maxRecDepth 400000 in
theorem data9_classes : ∀ s ∈ residualClasses, ∃ e ∈ data9, e.s = s := by
  decide

-- Every residue that is not allowed stores a progression with period 41 and
-- offset the residue.
set_option maxRecDepth 400000 in
theorem data9_cells : ∀ e ∈ data9, ∀ t < 41, e.a.getD t false = false →
    ∃ g, g ∈ e.f.getD t ([] : List Nine.Stage4Data.Prog4) ∧ g.P = 41 ∧ g.k = t := by
  decide

-- The facts of every stored face progression.
set_option maxRecDepth 400000 in
theorem data9_facts : ∀ e ∈ data9, ∀ c ∈ e.f, ∀ g ∈ c, FaceFacts 41 e.s g := by
  decide

-- The tables hold 1264 allowed residues and the records store 212
-- face progressions.
set_option maxRecDepth 400000 in
theorem counts9 :
    (data9.flatMap (fun e => e.a)).count true = 1264 ∧
      (data9.flatMap (fun e => e.f.flatMap id)).length = 212 := by
  decide

/-- An integer is undecided after stage 9 when it is undecided after stage
    8 and the residue of its index modulo 41 is allowed. -/
def Residual9 (n : Nat) : Prop :=
  Residual8 n ∧ InFaceTables data9 41 M9 n = true

/-- The cover of stage 9. -/
theorem reduce9 (n : Nat) (hn : 2 ≤ n) (h : ¬ Residual9 n) : Solvable n :=
  face_stage Residual8 reduce8 41 131710070791 M9 (by decide) (by decide) (by decide) (by decide)
    data9 data9_classes data9_cells data9_facts n hn h

/-- A least counterexample is undecided after stage 9. -/
theorem least9 (n : Nat) (hn : 2 ≤ n) (h : ¬ Solvable n) (_hmin : ∀ m, 2 ≤ m → m < n → Solvable m) :
    Residual9 n :=
  Classical.byContradiction (fun hc => h (reduce9 n hn hc))

#print axioms data9_classes
#print axioms data9_cells
#print axioms data9_facts
#print axioms counts9
#print axioms reduce9
#print axioms least9

end Nine.Stage9
