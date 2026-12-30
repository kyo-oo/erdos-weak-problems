import Proofs.Stage6

/- Stage 7: the prime 31 by faces (Proofs/Faces.lean).

   The records store 288 face progressions and the tables hold 828
   allowed residues modulo 31. An integer is undecided after stage 7 when it
   is undecided after stage 6 and the residue of its index modulo 31 is
   allowed for its base class. Every integer at least two that is not undecided
   after stage 7 is solvable, and a least counterexample is undecided after
   stage 7. Every statement is unconditional. -/
namespace Nine.Stage7
open Nine.Fractions Nine.Straus Nine.Cover Nine.Faces Nine.Stage4Data Nine.Stage6

-- The thirty six records of the prime 31.
set_option maxRecDepth 400000 in
def rec7_0 : FaceRec :=
  { s := 1,
    a := [true, true, true, true, true, true, true, false, true, true, true, false, true, false, true, false, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true],
    f := [[], [], [], [], [], [], [], [{ f := { a := 31, cp := 1, j := 2, c := 4, twoK := 8 }, P := 31, k := 7 }], [], [], [], [{ f := { a := 31, cp := 1, j := 1, c := 2, twoK := 8 }, P := 31, k := 11 }], [], [{ f := { a := 31, cp := 1, j := 0, c := 1, twoK := 4 }, P := 31, k := 13 }], [], [{ f := { a := 7, cp := 31, j := 2, c := 124, twoK := 8 }, P := 31, k := 15 }], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 7, cp := 31, j := 2, c := 124, twoK := 8 }, P := 31, k := 27 }], [], [], []] }

set_option maxRecDepth 400000 in
def rec7_1 : FaceRec :=
  { s := 169,
    a := [true, true, true, true, false, false, true, true, true, true, true, true, true, true, false, false, false, true, true, true, false, true, false, true, false, true, true, true, true, true, true],
    f := [[], [], [], [], [{ f := { a := 31, cp := 5, j := 1, c := 10, twoK := 8 }, P := 31, k := 4 }], [{ f := { a := 7, cp := 31, j := 2, c := 124, twoK := 8 }, P := 31, k := 5 }], [], [], [], [], [], [], [], [], [{ f := { a := 31, cp := 5, j := 0, c := 5, twoK := 4 }, P := 31, k := 14 }], [{ f := { a := 31, cp := 5, j := 2, c := 20, twoK := 8 }, P := 31, k := 15 }], [{ f := { a := 31, cp := 1, j := 2, c := 4, twoK := 8 }, P := 31, k := 16 }], [], [], [], [{ f := { a := 31, cp := 1, j := 1, c := 2, twoK := 8 }, P := 31, k := 20 }], [], [{ f := { a := 31, cp := 1, j := 0, c := 1, twoK := 4 }, P := 31, k := 22 }], [], [{ f := { a := 7, cp := 31, j := 2, c := 124, twoK := 8 }, P := 31, k := 24 }], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec7_2 : FaceRec :=
  { s := 289,
    a := [true, true, true, true, true, true, false, false, true, true, true, true, true, true, true, true, false, false, false, true, true, true, false, true, false, true, false, true, true, true, true],
    f := [[], [], [], [], [], [], [{ f := { a := 31, cp := 5, j := 1, c := 10, twoK := 8 }, P := 31, k := 6 }], [{ f := { a := 7, cp := 31, j := 0, c := 31, twoK := 4 }, P := 31, k := 7 }], [], [], [], [], [], [], [], [], [{ f := { a := 31, cp := 5, j := 0, c := 5, twoK := 4 }, P := 31, k := 16 }], [{ f := { a := 31, cp := 5, j := 2, c := 20, twoK := 8 }, P := 31, k := 17 }], [{ f := { a := 31, cp := 1, j := 2, c := 4, twoK := 8 }, P := 31, k := 18 }], [], [], [], [{ f := { a := 31, cp := 1, j := 1, c := 2, twoK := 8 }, P := 31, k := 22 }], [], [{ f := { a := 31, cp := 1, j := 0, c := 1, twoK := 4 }, P := 31, k := 24 }], [], [{ f := { a := 7, cp := 31, j := 0, c := 31, twoK := 4 }, P := 31, k := 26 }], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec7_3 : FaceRec :=
  { s := 361,
    a := [true, true, false, true, true, true, true, false, true, true, true, true, true, false, true, true, true, false, true, false, true, false, true, true, false, true, true, false, true, true, true],
    f := [[], [], [{ f := { a := 7, cp := 31, j := 1, c := 62, twoK := 8 }, P := 31, k := 2 }], [], [], [], [], [{ f := { a := 31, cp := 7, j := 0, c := 7, twoK := 4 }, P := 31, k := 7 }], [], [], [], [], [], [{ f := { a := 31, cp := 1, j := 2, c := 4, twoK := 8 }, P := 31, k := 13 }], [], [], [], [{ f := { a := 31, cp := 1, j := 1, c := 2, twoK := 8 }, P := 31, k := 17 }], [], [{ f := { a := 31, cp := 1, j := 0, c := 1, twoK := 4 }, P := 31, k := 19 }], [], [{ f := { a := 7, cp := 31, j := 1, c := 62, twoK := 8 }, P := 31, k := 21 }], [], [], [{ f := { a := 31, cp := 7, j := 1, c := 14, twoK := 8 }, P := 31, k := 24 }], [], [], [{ f := { a := 31, cp := 7, j := 2, c := 28, twoK := 8 }, P := 31, k := 27 }], [], [], []] }

set_option maxRecDepth 400000 in
def rec7_4 : FaceRec :=
  { s := 529,
    a := [true, true, false, true, true, false, true, true, true, true, false, false, true, true, false, true, false, true, true, true, false, false, false, true, true, true, false, true, false, false, false],
    f := [[], [], [{ f := { a := 31, cp := 7, j := 1, c := 14, twoK := 8 }, P := 31, k := 2 }], [], [], [{ f := { a := 31, cp := 7, j := 2, c := 28, twoK := 8 }, P := 31, k := 5 }], [], [], [], [], [{ f := { a := 31, cp := 5, j := 1, c := 10, twoK := 8 }, P := 31, k := 10 }], [{ f := { a := 7, cp := 31, j := 1, c := 62, twoK := 8 }, P := 31, k := 11 }], [], [], [{ f := { a := 31, cp := 35, j := 1, c := 70, twoK := 8 }, P := 31, k := 14 }], [], [{ f := { a := 31, cp := 7, j := 0, c := 7, twoK := 4 }, P := 31, k := 16 }], [], [], [], [{ f := { a := 31, cp := 5, j := 0, c := 5, twoK := 4 }, P := 31, k := 20 }], [{ f := { a := 31, cp := 5, j := 2, c := 20, twoK := 8 }, P := 31, k := 21 }], [{ f := { a := 31, cp := 1, j := 2, c := 4, twoK := 8 }, P := 31, k := 22 }], [], [], [], [{ f := { a := 31, cp := 1, j := 1, c := 2, twoK := 8 }, P := 31, k := 26 }], [], [{ f := { a := 31, cp := 1, j := 0, c := 1, twoK := 4 }, P := 31, k := 28 }], [{ f := { a := 31, cp := 35, j := 2, c := 140, twoK := 8 }, P := 31, k := 29 }], [{ f := { a := 7, cp := 31, j := 1, c := 62, twoK := 8 }, P := 31, k := 30 }]] }

set_option maxRecDepth 400000 in
def rec7_5 : FaceRec :=
  { s := 841,
    a := [true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, false, true, true, true, false, true, false, true, false, true],
    f := [[], [], [], [], [], [], [], [], [], [], [{ f := { a := 7, cp := 31, j := 2, c := 124, twoK := 8 }, P := 31, k := 10 }], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 31, cp := 1, j := 2, c := 4, twoK := 8 }, P := 31, k := 21 }], [], [], [], [{ f := { a := 31, cp := 1, j := 1, c := 2, twoK := 8 }, P := 31, k := 25 }], [], [{ f := { a := 31, cp := 1, j := 0, c := 1, twoK := 4 }, P := 31, k := 27 }], [], [{ f := { a := 7, cp := 31, j := 2, c := 124, twoK := 8 }, P := 31, k := 29 }], []] }

set_option maxRecDepth 400000 in
def rec7_6 : FaceRec :=
  { s := 961,
    a := [false, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, false, true, true, true, false, true, false, true],
    f := [[{ f := { a := 7, cp := 31, j := 0, c := 31, twoK := 4 }, P := 31, k := 0 }], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 7, cp := 31, j := 0, c := 31, twoK := 4 }, P := 31, k := 12 }], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 31, cp := 1, j := 2, c := 4, twoK := 8 }, P := 31, k := 23 }], [], [], [], [{ f := { a := 31, cp := 1, j := 1, c := 2, twoK := 8 }, P := 31, k := 27 }], [], [{ f := { a := 31, cp := 1, j := 0, c := 1, twoK := 4 }, P := 31, k := 29 }], []] }

set_option maxRecDepth 400000 in
def rec7_7 : FaceRec :=
  { s := 1201,
    a := [false, true, false, true, false, false, false, false, false, false, false, true, true, false, false, true, false, true, true, true, true, false, false, true, true, true, true, false, true, true, true],
    f := [[{ f := { a := 31, cp := 1, j := 1, c := 2, twoK := 8 }, P := 31, k := 0 }], [], [{ f := { a := 31, cp := 1, j := 0, c := 1, twoK := 4 }, P := 31, k := 2 }], [], [{ f := { a := 7, cp := 31, j := 1, c := 62, twoK := 8 }, P := 31, k := 4 }], [{ f := { a := 31, cp := 77, j := 0, c := 77, twoK := 4 }, P := 31, k := 5 }], [{ f := { a := 31, cp := 77, j := 1, c := 154, twoK := 8 }, P := 31, k := 6 }], [{ f := { a := 31, cp := 7, j := 1, c := 14, twoK := 8 }, P := 31, k := 7 }], [{ f := { a := 31, cp := 77, j := 2, c := 308, twoK := 8 }, P := 31, k := 8 }], [{ f := { a := 31, cp := 11, j := 2, c := 44, twoK := 8 }, P := 31, k := 9 }], [{ f := { a := 31, cp := 7, j := 2, c := 28, twoK := 8 }, P := 31, k := 10 }], [], [], [{ f := { a := 31, cp := 11, j := 0, c := 11, twoK := 4 }, P := 31, k := 13 }], [{ f := { a := 11, cp := 93, j := 0, c := 93, twoK := 4 }, P := 31, k := 14 }], [], [{ f := { a := 7, cp := 31, j := 1, c := 62, twoK := 8 }, P := 31, k := 16 }], [], [], [], [], [{ f := { a := 31, cp := 7, j := 0, c := 7, twoK := 4 }, P := 31, k := 21 }], [{ f := { a := 31, cp := 11, j := 1, c := 22, twoK := 8 }, P := 31, k := 22 }], [], [], [], [], [{ f := { a := 31, cp := 1, j := 2, c := 4, twoK := 8 }, P := 31, k := 27 }], [], [], []] }

set_option maxRecDepth 400000 in
def rec7_8 : FaceRec :=
  { s := 1369,
    a := [true, true, true, false, false, false, false, true, true, false, true, false, false, false, true, true, false, true, true, false, true, true, true, true, false, false, true, true, false, true, false],
    f := [[], [], [], [{ f := { a := 31, cp := 5, j := 0, c := 5, twoK := 4 }, P := 31, k := 3 }], [{ f := { a := 31, cp := 5, j := 2, c := 20, twoK := 8 }, P := 31, k := 4 }], [{ f := { a := 31, cp := 1, j := 2, c := 4, twoK := 8 }, P := 31, k := 5 }], [{ f := { a := 231, cp := 31, j := 1, c := 62, twoK := 8 }, P := 31, k := 6 }], [], [], [{ f := { a := 31, cp := 1, j := 1, c := 2, twoK := 8 }, P := 31, k := 9 }], [], [{ f := { a := 31, cp := 1, j := 0, c := 1, twoK := 4 }, P := 31, k := 11 }], [{ f := { a := 31, cp := 35, j := 2, c := 140, twoK := 8 }, P := 31, k := 12 }], [{ f := { a := 7, cp := 31, j := 1, c := 62, twoK := 8 }, P := 31, k := 13 }], [], [], [{ f := { a := 31, cp := 7, j := 1, c := 14, twoK := 8 }, P := 31, k := 16 }], [], [], [{ f := { a := 31, cp := 7, j := 2, c := 28, twoK := 8 }, P := 31, k := 19 }], [], [], [], [], [{ f := { a := 31, cp := 5, j := 1, c := 10, twoK := 8 }, P := 31, k := 24 }], [{ f := { a := 7, cp := 31, j := 1, c := 62, twoK := 8 }, P := 31, k := 25 }], [], [], [{ f := { a := 31, cp := 35, j := 1, c := 70, twoK := 8 }, P := 31, k := 28 }], [], [{ f := { a := 31, cp := 7, j := 0, c := 7, twoK := 4 }, P := 31, k := 30 }]] }

set_option maxRecDepth 400000 in
def rec7_9 : FaceRec :=
  { s := 1681,
    a := [true, true, true, true, false, true, true, true, false, true, false, true, false, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true],
    f := [[], [], [], [], [{ f := { a := 31, cp := 1, j := 2, c := 4, twoK := 8 }, P := 31, k := 4 }], [], [], [], [{ f := { a := 31, cp := 1, j := 1, c := 2, twoK := 8 }, P := 31, k := 8 }], [], [{ f := { a := 31, cp := 1, j := 0, c := 1, twoK := 4 }, P := 31, k := 10 }], [], [{ f := { a := 7, cp := 31, j := 2, c := 124, twoK := 8 }, P := 31, k := 12 }], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 7, cp := 31, j := 2, c := 124, twoK := 8 }, P := 31, k := 24 }], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec7_10 : FaceRec :=
  { s := 1849,
    a := [true, false, false, true, true, true, true, true, true, true, true, false, false, false, true, true, true, false, true, false, true, false, true, true, true, true, true, true, true, true, true],
    f := [[], [{ f := { a := 31, cp := 5, j := 1, c := 10, twoK := 8 }, P := 31, k := 1 }], [{ f := { a := 7, cp := 31, j := 2, c := 124, twoK := 8 }, P := 31, k := 2 }], [], [], [], [], [], [], [], [], [{ f := { a := 31, cp := 5, j := 0, c := 5, twoK := 4 }, P := 31, k := 11 }], [{ f := { a := 31, cp := 5, j := 2, c := 20, twoK := 8 }, P := 31, k := 12 }], [{ f := { a := 31, cp := 1, j := 2, c := 4, twoK := 8 }, P := 31, k := 13 }], [], [], [], [{ f := { a := 31, cp := 1, j := 1, c := 2, twoK := 8 }, P := 31, k := 17 }], [], [{ f := { a := 31, cp := 1, j := 0, c := 1, twoK := 4 }, P := 31, k := 19 }], [], [{ f := { a := 7, cp := 31, j := 2, c := 124, twoK := 8 }, P := 31, k := 21 }], [], [], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec7_11 : FaceRec :=
  { s := 2041,
    a := [true, true, true, true, false, true, true, true, true, true, false, true, true, true, false, true, false, true, false, true, true, false, true, true, false, true, true, true, true, true, false],
    f := [[], [], [], [], [{ f := { a := 31, cp := 7, j := 0, c := 7, twoK := 4 }, P := 31, k := 4 }], [], [], [], [], [], [{ f := { a := 31, cp := 1, j := 2, c := 4, twoK := 8 }, P := 31, k := 10 }], [], [], [], [{ f := { a := 31, cp := 1, j := 1, c := 2, twoK := 8 }, P := 31, k := 14 }], [], [{ f := { a := 31, cp := 1, j := 0, c := 1, twoK := 4 }, P := 31, k := 16 }], [], [{ f := { a := 7, cp := 31, j := 1, c := 62, twoK := 8 }, P := 31, k := 18 }], [], [], [{ f := { a := 31, cp := 7, j := 1, c := 14, twoK := 8 }, P := 31, k := 21 }], [], [], [{ f := { a := 31, cp := 7, j := 2, c := 28, twoK := 8 }, P := 31, k := 24 }], [], [], [], [], [], [{ f := { a := 7, cp := 31, j := 1, c := 62, twoK := 8 }, P := 31, k := 30 }]] }

set_option maxRecDepth 400000 in
def rec7_12 : FaceRec :=
  { s := 2209,
    a := [true, true, false, true, true, true, true, false, false, true, true, false, true, false, true, true, true, false, false, false, true, true, true, false, true, false, false, false, true, true, false],
    f := [[], [], [{ f := { a := 31, cp := 7, j := 2, c := 28, twoK := 8 }, P := 31, k := 2 }], [], [], [], [], [{ f := { a := 31, cp := 5, j := 1, c := 10, twoK := 8 }, P := 31, k := 7 }], [{ f := { a := 7, cp := 31, j := 1, c := 62, twoK := 8 }, P := 31, k := 8 }], [], [], [{ f := { a := 31, cp := 35, j := 1, c := 70, twoK := 8 }, P := 31, k := 11 }], [], [{ f := { a := 31, cp := 7, j := 0, c := 7, twoK := 4 }, P := 31, k := 13 }], [], [], [], [{ f := { a := 31, cp := 5, j := 0, c := 5, twoK := 4 }, P := 31, k := 17 }], [{ f := { a := 31, cp := 5, j := 2, c := 20, twoK := 8 }, P := 31, k := 18 }], [{ f := { a := 31, cp := 1, j := 2, c := 4, twoK := 8 }, P := 31, k := 19 }], [], [], [], [{ f := { a := 31, cp := 1, j := 1, c := 2, twoK := 8 }, P := 31, k := 23 }], [], [{ f := { a := 31, cp := 1, j := 0, c := 1, twoK := 4 }, P := 31, k := 25 }], [{ f := { a := 31, cp := 35, j := 2, c := 140, twoK := 8 }, P := 31, k := 26 }], [{ f := { a := 7, cp := 31, j := 1, c := 62, twoK := 8 }, P := 31, k := 27 }], [], [], [{ f := { a := 31, cp := 7, j := 1, c := 14, twoK := 8 }, P := 31, k := 30 }]] }

set_option maxRecDepth 400000 in
def rec7_13 : FaceRec :=
  { s := 2521,
    a := [false, true, true, true, false, false, true, false, true, true, true, true, true, false, true, true, true, true, false, true, true, true, false, true, false, true, false, true, true, true, true],
    f := [[{ f := { a := 31, cp := 11, j := 2, c := 44, twoK := 8 }, P := 31, k := 0 }], [], [], [], [{ f := { a := 31, cp := 11, j := 0, c := 11, twoK := 4 }, P := 31, k := 4 }], [{ f := { a := 11, cp := 93, j := 0, c := 93, twoK := 4 }, P := 31, k := 5 }], [], [{ f := { a := 7, cp := 31, j := 2, c := 124, twoK := 8 }, P := 31, k := 7 }], [], [], [], [], [], [{ f := { a := 31, cp := 11, j := 1, c := 22, twoK := 8 }, P := 31, k := 13 }], [], [], [], [], [{ f := { a := 31, cp := 1, j := 2, c := 4, twoK := 8 }, P := 31, k := 18 }], [], [], [], [{ f := { a := 31, cp := 1, j := 1, c := 2, twoK := 8 }, P := 31, k := 22 }], [], [{ f := { a := 31, cp := 1, j := 0, c := 1, twoK := 4 }, P := 31, k := 24 }], [], [{ f := { a := 7, cp := 31, j := 2, c := 124, twoK := 8 }, P := 31, k := 26 }], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec7_14 : FaceRec :=
  { s := 2641,
    a := [true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, false, true, true, true, false, true, false, true, false, true, true],
    f := [[], [], [], [], [], [], [], [], [], [{ f := { a := 7, cp := 31, j := 0, c := 31, twoK := 4 }, P := 31, k := 9 }], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 31, cp := 1, j := 2, c := 4, twoK := 8 }, P := 31, k := 20 }], [], [], [], [{ f := { a := 31, cp := 1, j := 1, c := 2, twoK := 8 }, P := 31, k := 24 }], [], [{ f := { a := 31, cp := 1, j := 0, c := 1, twoK := 4 }, P := 31, k := 26 }], [], [{ f := { a := 7, cp := 31, j := 0, c := 31, twoK := 4 }, P := 31, k := 28 }], [], []] }

set_option maxRecDepth 400000 in
def rec7_15 : FaceRec :=
  { s := 2689,
    a := [false, true, false, true, false, true, true, true, true, true, true, true, true, true, true, false, false, true, true, true, true, true, true, true, true, false, false, false, true, true, true],
    f := [[{ f := { a := 31, cp := 1, j := 1, c := 2, twoK := 8 }, P := 31, k := 0 }], [], [{ f := { a := 31, cp := 1, j := 0, c := 1, twoK := 4 }, P := 31, k := 2 }], [], [{ f := { a := 7, cp := 31, j := 2, c := 124, twoK := 8 }, P := 31, k := 4 }], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 31, cp := 5, j := 1, c := 10, twoK := 8 }, P := 31, k := 15 }], [{ f := { a := 7, cp := 31, j := 2, c := 124, twoK := 8 }, P := 31, k := 16 }], [], [], [], [], [], [], [], [], [{ f := { a := 31, cp := 5, j := 0, c := 5, twoK := 4 }, P := 31, k := 25 }], [{ f := { a := 31, cp := 5, j := 2, c := 20, twoK := 8 }, P := 31, k := 26 }], [{ f := { a := 31, cp := 1, j := 2, c := 4, twoK := 8 }, P := 31, k := 27 }], [], [], []] }

set_option maxRecDepth 400000 in
def rec7_16 : FaceRec :=
  { s := 2809,
    a := [true, true, false, true, false, true, false, true, true, true, true, true, true, true, true, true, true, false, false, true, true, true, true, true, true, true, true, false, false, false, true],
    f := [[], [], [{ f := { a := 31, cp := 1, j := 1, c := 2, twoK := 8 }, P := 31, k := 2 }], [], [{ f := { a := 31, cp := 1, j := 0, c := 1, twoK := 4 }, P := 31, k := 4 }], [], [{ f := { a := 7, cp := 31, j := 0, c := 31, twoK := 4 }, P := 31, k := 6 }], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 31, cp := 5, j := 1, c := 10, twoK := 8 }, P := 31, k := 17 }], [{ f := { a := 7, cp := 31, j := 0, c := 31, twoK := 4 }, P := 31, k := 18 }], [], [], [], [], [], [], [], [], [{ f := { a := 31, cp := 5, j := 0, c := 5, twoK := 4 }, P := 31, k := 27 }], [{ f := { a := 31, cp := 5, j := 2, c := 20, twoK := 8 }, P := 31, k := 28 }], [{ f := { a := 31, cp := 1, j := 2, c := 4, twoK := 8 }, P := 31, k := 29 }], []] }

set_option maxRecDepth 400000 in
def rec7_17 : FaceRec :=
  { s := 3361,
    a := [true, false, true, true, true, false, true, false, true, false, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true],
    f := [[], [{ f := { a := 31, cp := 1, j := 2, c := 4, twoK := 8 }, P := 31, k := 1 }], [], [], [], [{ f := { a := 31, cp := 1, j := 1, c := 2, twoK := 8 }, P := 31, k := 5 }], [], [{ f := { a := 31, cp := 1, j := 0, c := 1, twoK := 4 }, P := 31, k := 7 }], [], [{ f := { a := 7, cp := 31, j := 2, c := 124, twoK := 8 }, P := 31, k := 9 }], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 7, cp := 31, j := 2, c := 124, twoK := 8 }, P := 31, k := 21 }], [], [], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec7_18 : FaceRec :=
  { s := 3481,
    a := [true, true, true, false, true, true, true, false, true, false, true, false, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true],
    f := [[], [], [], [{ f := { a := 31, cp := 1, j := 2, c := 4, twoK := 8 }, P := 31, k := 3 }], [], [], [], [{ f := { a := 31, cp := 1, j := 1, c := 2, twoK := 8 }, P := 31, k := 7 }], [], [{ f := { a := 31, cp := 1, j := 0, c := 1, twoK := 4 }, P := 31, k := 9 }], [], [{ f := { a := 7, cp := 31, j := 0, c := 31, twoK := 4 }, P := 31, k := 11 }], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 7, cp := 31, j := 0, c := 31, twoK := 4 }, P := 31, k := 23 }], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec7_19 : FaceRec :=
  { s := 3529,
    a := [true, true, true, true, true, true, true, true, false, false, false, true, true, true, false, true, false, true, false, true, true, true, true, true, true, true, true, true, true, false, false],
    f := [[], [], [], [], [], [], [], [], [{ f := { a := 31, cp := 5, j := 0, c := 5, twoK := 4 }, P := 31, k := 8 }], [{ f := { a := 31, cp := 5, j := 2, c := 20, twoK := 8 }, P := 31, k := 9 }], [{ f := { a := 31, cp := 1, j := 2, c := 4, twoK := 8 }, P := 31, k := 10 }], [], [], [], [{ f := { a := 31, cp := 1, j := 1, c := 2, twoK := 8 }, P := 31, k := 14 }], [], [{ f := { a := 31, cp := 1, j := 0, c := 1, twoK := 4 }, P := 31, k := 16 }], [], [{ f := { a := 7, cp := 31, j := 2, c := 124, twoK := 8 }, P := 31, k := 18 }], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 31, cp := 5, j := 1, c := 10, twoK := 8 }, P := 31, k := 29 }], [{ f := { a := 7, cp := 31, j := 2, c := 124, twoK := 8 }, P := 31, k := 30 }]] }

set_option maxRecDepth 400000 in
def rec7_20 : FaceRec :=
  { s := 3721,
    a := [true, false, true, true, true, true, true, false, true, true, true, false, true, false, true, false, true, true, false, true, true, false, true, true, true, true, true, false, true, true, true],
    f := [[], [{ f := { a := 31, cp := 7, j := 0, c := 7, twoK := 4 }, P := 31, k := 1 }], [], [], [], [], [], [{ f := { a := 31, cp := 1, j := 2, c := 4, twoK := 8 }, P := 31, k := 7 }], [], [], [], [{ f := { a := 31, cp := 1, j := 1, c := 2, twoK := 8 }, P := 31, k := 11 }], [], [{ f := { a := 31, cp := 1, j := 0, c := 1, twoK := 4 }, P := 31, k := 13 }], [], [{ f := { a := 7, cp := 31, j := 1, c := 62, twoK := 8 }, P := 31, k := 15 }], [], [], [{ f := { a := 31, cp := 7, j := 1, c := 14, twoK := 8 }, P := 31, k := 18 }], [], [], [{ f := { a := 31, cp := 7, j := 2, c := 28, twoK := 8 }, P := 31, k := 21 }], [], [], [], [], [], [{ f := { a := 7, cp := 31, j := 1, c := 62, twoK := 8 }, P := 31, k := 27 }], [], [], []] }

set_option maxRecDepth 400000 in
def rec7_21 : FaceRec :=
  { s := 4321,
    a := [true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, false, true, true, true, false, true, false, true, false, true, true, true, true, true],
    f := [[], [], [], [], [], [], [{ f := { a := 7, cp := 31, j := 0, c := 31, twoK := 4 }, P := 31, k := 6 }], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 31, cp := 1, j := 2, c := 4, twoK := 8 }, P := 31, k := 17 }], [], [], [], [{ f := { a := 31, cp := 1, j := 1, c := 2, twoK := 8 }, P := 31, k := 21 }], [], [{ f := { a := 31, cp := 1, j := 0, c := 1, twoK := 4 }, P := 31, k := 23 }], [], [{ f := { a := 7, cp := 31, j := 0, c := 31, twoK := 4 }, P := 31, k := 25 }], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec7_22 : FaceRec :=
  { s := 4489,
    a := [true, false, true, false, true, true, true, true, true, true, true, true, true, true, false, false, true, true, true, true, true, true, true, true, false, false, false, true, true, true, false],
    f := [[], [{ f := { a := 31, cp := 1, j := 0, c := 1, twoK := 4 }, P := 31, k := 1 }], [], [{ f := { a := 7, cp := 31, j := 0, c := 31, twoK := 4 }, P := 31, k := 3 }], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 31, cp := 5, j := 1, c := 10, twoK := 8 }, P := 31, k := 14 }], [{ f := { a := 7, cp := 31, j := 0, c := 31, twoK := 4 }, P := 31, k := 15 }], [], [], [], [], [], [], [], [], [{ f := { a := 31, cp := 5, j := 0, c := 5, twoK := 4 }, P := 31, k := 24 }], [{ f := { a := 31, cp := 5, j := 2, c := 20, twoK := 8 }, P := 31, k := 25 }], [{ f := { a := 31, cp := 1, j := 2, c := 4, twoK := 8 }, P := 31, k := 26 }], [], [], [], [{ f := { a := 31, cp := 1, j := 1, c := 2, twoK := 8 }, P := 31, k := 30 }]] }

set_option maxRecDepth 400000 in
def rec7_23 : FaceRec :=
  { s := 5041,
    a := [true, true, false, true, false, true, false, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, false, true],
    f := [[], [], [{ f := { a := 31, cp := 1, j := 1, c := 2, twoK := 8 }, P := 31, k := 2 }], [], [{ f := { a := 31, cp := 1, j := 0, c := 1, twoK := 4 }, P := 31, k := 4 }], [], [{ f := { a := 7, cp := 31, j := 2, c := 124, twoK := 8 }, P := 31, k := 6 }], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 7, cp := 31, j := 2, c := 124, twoK := 8 }, P := 31, k := 18 }], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 31, cp := 1, j := 2, c := 4, twoK := 8 }, P := 31, k := 29 }], []] }

set_option maxRecDepth 400000 in
def rec7_24 : FaceRec :=
  { s := 5161,
    a := [false, true, true, true, false, true, false, true, false, true, true, true, true, false, true, true, true, false, false, true, false, true, true, true, true, true, false, true, true, true, true],
    f := [[{ f := { a := 31, cp := 1, j := 2, c := 4, twoK := 8 }, P := 31, k := 0 }], [], [], [], [{ f := { a := 31, cp := 1, j := 1, c := 2, twoK := 8 }, P := 31, k := 4 }], [], [{ f := { a := 31, cp := 1, j := 0, c := 1, twoK := 4 }, P := 31, k := 6 }], [], [{ f := { a := 7, cp := 31, j := 0, c := 31, twoK := 4 }, P := 31, k := 8 }], [], [], [], [], [{ f := { a := 31, cp := 11, j := 2, c := 44, twoK := 8 }, P := 31, k := 13 }], [], [], [], [{ f := { a := 31, cp := 11, j := 0, c := 11, twoK := 4 }, P := 31, k := 17 }], [{ f := { a := 11, cp := 93, j := 0, c := 93, twoK := 4 }, P := 31, k := 18 }], [], [{ f := { a := 7, cp := 31, j := 0, c := 31, twoK := 4 }, P := 31, k := 20 }], [], [], [], [], [], [{ f := { a := 31, cp := 11, j := 1, c := 22, twoK := 8 }, P := 31, k := 26 }], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec7_25 : FaceRec :=
  { s := 5329,
    a := [true, true, true, true, true, true, true, false, false, false, true, true, true, false, true, false, true, false, true, true, true, true, true, true, true, true, true, true, false, false, true],
    f := [[], [], [], [], [], [], [], [{ f := { a := 31, cp := 5, j := 0, c := 5, twoK := 4 }, P := 31, k := 7 }], [{ f := { a := 31, cp := 5, j := 2, c := 20, twoK := 8 }, P := 31, k := 8 }], [{ f := { a := 31, cp := 1, j := 2, c := 4, twoK := 8 }, P := 31, k := 9 }], [], [], [], [{ f := { a := 31, cp := 1, j := 1, c := 2, twoK := 8 }, P := 31, k := 13 }], [], [{ f := { a := 31, cp := 1, j := 0, c := 1, twoK := 4 }, P := 31, k := 15 }], [], [{ f := { a := 7, cp := 31, j := 0, c := 31, twoK := 4 }, P := 31, k := 17 }], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 31, cp := 5, j := 1, c := 10, twoK := 8 }, P := 31, k := 28 }], [{ f := { a := 7, cp := 31, j := 0, c := 31, twoK := 4 }, P := 31, k := 29 }], []] }

set_option maxRecDepth 400000 in
def rec7_26 : FaceRec :=
  { s := 5569,
    a := [true, false, false, true, true, false, true, false, true, true, true, false, false, false, true, true, true, false, true, false, false, false, true, true, false, true, true, false, true, true, true],
    f := [[], [{ f := { a := 31, cp := 5, j := 1, c := 10, twoK := 8 }, P := 31, k := 1 }], [{ f := { a := 7, cp := 31, j := 1, c := 62, twoK := 8 }, P := 31, k := 2 }], [], [], [{ f := { a := 31, cp := 35, j := 1, c := 70, twoK := 8 }, P := 31, k := 5 }], [], [{ f := { a := 31, cp := 7, j := 0, c := 7, twoK := 4 }, P := 31, k := 7 }], [], [], [], [{ f := { a := 31, cp := 5, j := 0, c := 5, twoK := 4 }, P := 31, k := 11 }], [{ f := { a := 31, cp := 5, j := 2, c := 20, twoK := 8 }, P := 31, k := 12 }], [{ f := { a := 31, cp := 1, j := 2, c := 4, twoK := 8 }, P := 31, k := 13 }], [], [], [], [{ f := { a := 31, cp := 1, j := 1, c := 2, twoK := 8 }, P := 31, k := 17 }], [], [{ f := { a := 31, cp := 1, j := 0, c := 1, twoK := 4 }, P := 31, k := 19 }], [{ f := { a := 31, cp := 35, j := 2, c := 140, twoK := 8 }, P := 31, k := 20 }], [{ f := { a := 7, cp := 31, j := 1, c := 62, twoK := 8 }, P := 31, k := 21 }], [], [], [{ f := { a := 31, cp := 7, j := 1, c := 14, twoK := 8 }, P := 31, k := 24 }], [], [], [{ f := { a := 31, cp := 7, j := 2, c := 28, twoK := 8 }, P := 31, k := 27 }], [], [], []] }

set_option maxRecDepth 400000 in
def rec7_27 : FaceRec :=
  { s := 6001,
    a := [true, true, true, false, true, true, true, true, true, true, true, true, true, true, false, true, true, true, false, true, false, true, false, true, true, true, true, true, true, true, true],
    f := [[], [], [], [{ f := { a := 7, cp := 31, j := 0, c := 31, twoK := 4 }, P := 31, k := 3 }], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 31, cp := 1, j := 2, c := 4, twoK := 8 }, P := 31, k := 14 }], [], [], [], [{ f := { a := 31, cp := 1, j := 1, c := 2, twoK := 8 }, P := 31, k := 18 }], [], [{ f := { a := 31, cp := 1, j := 0, c := 1, twoK := 4 }, P := 31, k := 20 }], [], [{ f := { a := 7, cp := 31, j := 0, c := 31, twoK := 4 }, P := 31, k := 22 }], [], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec7_28 : FaceRec :=
  { s := 6169,
    a := [false, true, true, true, true, true, true, true, true, true, true, false, false, true, true, true, true, true, true, true, true, false, false, false, true, true, true, false, true, false, true],
    f := [[{ f := { a := 7, cp := 31, j := 0, c := 31, twoK := 4 }, P := 31, k := 0 }], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 31, cp := 5, j := 1, c := 10, twoK := 8 }, P := 31, k := 11 }], [{ f := { a := 7, cp := 31, j := 0, c := 31, twoK := 4 }, P := 31, k := 12 }], [], [], [], [], [], [], [], [], [{ f := { a := 31, cp := 5, j := 0, c := 5, twoK := 4 }, P := 31, k := 21 }], [{ f := { a := 31, cp := 5, j := 2, c := 20, twoK := 8 }, P := 31, k := 22 }], [{ f := { a := 31, cp := 1, j := 2, c := 4, twoK := 8 }, P := 31, k := 23 }], [], [], [], [{ f := { a := 31, cp := 1, j := 1, c := 2, twoK := 8 }, P := 31, k := 27 }], [], [{ f := { a := 31, cp := 1, j := 0, c := 1, twoK := 4 }, P := 31, k := 29 }], []] }

set_option maxRecDepth 400000 in
def rec7_29 : FaceRec :=
  { s := 6241,
    a := [true, false, true, true, true, true, true, false, true, true, true, true, false, true, true, true, true, true, false, true, true, true, false, true, false, true, false, true, true, false, true],
    f := [[], [{ f := { a := 31, cp := 7, j := 2, c := 28, twoK := 8 }, P := 31, k := 1 }], [], [], [], [], [], [{ f := { a := 7, cp := 31, j := 1, c := 62, twoK := 8 }, P := 31, k := 7 }], [], [], [], [], [{ f := { a := 31, cp := 7, j := 0, c := 7, twoK := 4 }, P := 31, k := 12 }], [], [], [], [], [], [{ f := { a := 31, cp := 1, j := 2, c := 4, twoK := 8 }, P := 31, k := 18 }], [], [], [], [{ f := { a := 31, cp := 1, j := 1, c := 2, twoK := 8 }, P := 31, k := 22 }], [], [{ f := { a := 31, cp := 1, j := 0, c := 1, twoK := 4 }, P := 31, k := 24 }], [], [{ f := { a := 7, cp := 31, j := 1, c := 62, twoK := 8 }, P := 31, k := 26 }], [], [], [{ f := { a := 31, cp := 7, j := 1, c := 14, twoK := 8 }, P := 31, k := 29 }], []] }

set_option maxRecDepth 400000 in
def rec7_30 : FaceRec :=
  { s := 6889,
    a := [true, true, false, false, false, true, true, true, false, true, false, true, false, true, true, true, true, true, true, true, true, true, true, false, false, true, true, true, true, true, true],
    f := [[], [], [{ f := { a := 31, cp := 5, j := 0, c := 5, twoK := 4 }, P := 31, k := 2 }], [{ f := { a := 31, cp := 5, j := 2, c := 20, twoK := 8 }, P := 31, k := 3 }], [{ f := { a := 31, cp := 1, j := 2, c := 4, twoK := 8 }, P := 31, k := 4 }], [], [], [], [{ f := { a := 31, cp := 1, j := 1, c := 2, twoK := 8 }, P := 31, k := 8 }], [], [{ f := { a := 31, cp := 1, j := 0, c := 1, twoK := 4 }, P := 31, k := 10 }], [], [{ f := { a := 7, cp := 31, j := 2, c := 124, twoK := 8 }, P := 31, k := 12 }], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 31, cp := 5, j := 1, c := 10, twoK := 8 }, P := 31, k := 23 }], [{ f := { a := 7, cp := 31, j := 2, c := 124, twoK := 8 }, P := 31, k := 24 }], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec7_31 : FaceRec :=
  { s := 7561,
    a := [true, true, true, true, true, true, true, true, true, false, true, true, true, false, true, false, true, false, true, true, true, true, true, true, true, true, true, true, true, false, true],
    f := [[], [], [], [], [], [], [], [], [], [{ f := { a := 31, cp := 1, j := 2, c := 4, twoK := 8 }, P := 31, k := 9 }], [], [], [], [{ f := { a := 31, cp := 1, j := 1, c := 2, twoK := 8 }, P := 31, k := 13 }], [], [{ f := { a := 31, cp := 1, j := 0, c := 1, twoK := 4 }, P := 31, k := 15 }], [], [{ f := { a := 7, cp := 31, j := 2, c := 124, twoK := 8 }, P := 31, k := 17 }], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 7, cp := 31, j := 2, c := 124, twoK := 8 }, P := 31, k := 29 }], []] }

set_option maxRecDepth 400000 in
def rec7_32 : FaceRec :=
  { s := 7681,
    a := [false, true, true, true, true, true, true, true, true, true, true, false, true, true, true, false, true, false, true, false, true, true, true, true, true, true, true, true, true, true, true],
    f := [[{ f := { a := 7, cp := 31, j := 0, c := 31, twoK := 4 }, P := 31, k := 0 }], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 31, cp := 1, j := 2, c := 4, twoK := 8 }, P := 31, k := 11 }], [], [], [], [{ f := { a := 31, cp := 1, j := 1, c := 2, twoK := 8 }, P := 31, k := 15 }], [], [{ f := { a := 31, cp := 1, j := 0, c := 1, twoK := 4 }, P := 31, k := 17 }], [], [{ f := { a := 7, cp := 31, j := 0, c := 31, twoK := 4 }, P := 31, k := 19 }], [], [], [], [], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec7_33 : FaceRec :=
  { s := 7921,
    a := [true, true, true, true, false, true, true, true, true, false, true, true, true, true, true, false, true, true, true, false, true, false, true, false, true, true, false, true, true, false, true],
    f := [[], [], [], [], [{ f := { a := 7, cp := 31, j := 1, c := 62, twoK := 8 }, P := 31, k := 4 }], [], [], [], [], [{ f := { a := 31, cp := 7, j := 0, c := 7, twoK := 4 }, P := 31, k := 9 }], [], [], [], [], [], [{ f := { a := 31, cp := 1, j := 2, c := 4, twoK := 8 }, P := 31, k := 15 }], [], [], [], [{ f := { a := 31, cp := 1, j := 1, c := 2, twoK := 8 }, P := 31, k := 19 }], [], [{ f := { a := 31, cp := 1, j := 0, c := 1, twoK := 4 }, P := 31, k := 21 }], [], [{ f := { a := 7, cp := 31, j := 1, c := 62, twoK := 8 }, P := 31, k := 23 }], [], [], [{ f := { a := 31, cp := 7, j := 1, c := 14, twoK := 8 }, P := 31, k := 26 }], [], [], [{ f := { a := 31, cp := 7, j := 2, c := 28, twoK := 8 }, P := 31, k := 29 }], []] }

set_option maxRecDepth 400000 in
def rec7_34 : FaceRec :=
  { s := 8089,
    a := [false, false, true, true, false, true, true, false, true, true, true, true, false, false, true, true, false, true, false, true, true, true, false, false, false, true, true, true, false, true, false],
    f := [[{ f := { a := 31, cp := 35, j := 2, c := 140, twoK := 8 }, P := 31, k := 0 }], [{ f := { a := 7, cp := 31, j := 1, c := 62, twoK := 8 }, P := 31, k := 1 }], [], [], [{ f := { a := 31, cp := 7, j := 1, c := 14, twoK := 8 }, P := 31, k := 4 }], [], [], [{ f := { a := 31, cp := 7, j := 2, c := 28, twoK := 8 }, P := 31, k := 7 }], [], [], [], [], [{ f := { a := 31, cp := 5, j := 1, c := 10, twoK := 8 }, P := 31, k := 12 }], [{ f := { a := 7, cp := 31, j := 1, c := 62, twoK := 8 }, P := 31, k := 13 }], [], [], [{ f := { a := 31, cp := 35, j := 1, c := 70, twoK := 8 }, P := 31, k := 16 }], [], [{ f := { a := 31, cp := 7, j := 0, c := 7, twoK := 4 }, P := 31, k := 18 }], [], [], [], [{ f := { a := 31, cp := 5, j := 0, c := 5, twoK := 4 }, P := 31, k := 22 }], [{ f := { a := 31, cp := 5, j := 2, c := 20, twoK := 8 }, P := 31, k := 23 }], [{ f := { a := 31, cp := 1, j := 2, c := 4, twoK := 8 }, P := 31, k := 24 }], [], [], [], [{ f := { a := 31, cp := 1, j := 1, c := 2, twoK := 8 }, P := 31, k := 28 }], [], [{ f := { a := 31, cp := 1, j := 0, c := 1, twoK := 4 }, P := 31, k := 30 }]] }

set_option maxRecDepth 400000 in
def rec7_35 : FaceRec :=
  { s := 8761,
    a := [true, true, false, true, false, true, false, true, true, false, true, true, false, true, true, true, true, true, false, true, true, true, true, false, true, true, true, true, true, false, false],
    f := [[], [], [{ f := { a := 31, cp := 1, j := 1, c := 2, twoK := 8 }, P := 31, k := 2 }], [], [{ f := { a := 31, cp := 1, j := 0, c := 1, twoK := 4 }, P := 31, k := 4 }], [], [{ f := { a := 7, cp := 31, j := 1, c := 62, twoK := 8 }, P := 31, k := 6 }], [], [], [{ f := { a := 31, cp := 7, j := 1, c := 14, twoK := 8 }, P := 31, k := 9 }], [], [], [{ f := { a := 31, cp := 7, j := 2, c := 28, twoK := 8 }, P := 31, k := 12 }], [], [], [], [], [], [{ f := { a := 7, cp := 31, j := 1, c := 62, twoK := 8 }, P := 31, k := 18 }], [], [], [], [], [{ f := { a := 31, cp := 7, j := 0, c := 7, twoK := 4 }, P := 31, k := 23 }], [], [], [], [], [], [{ f := { a := 31, cp := 1, j := 2, c := 4, twoK := 8 }, P := 31, k := 29 }], [{ f := { a := 231, cp := 31, j := 1, c := 62, twoK := 8 }, P := 31, k := 30 }]] }

/-- The thirty six records of the prime 31. -/
def data7 : List FaceRec :=
  [rec7_0, rec7_1, rec7_2, rec7_3, rec7_4, rec7_5, rec7_6, rec7_7, rec7_8, rec7_9, rec7_10, rec7_11, rec7_12, rec7_13, rec7_14, rec7_15, rec7_16, rec7_17, rec7_18, rec7_19, rec7_20, rec7_21, rec7_22, rec7_23, rec7_24, rec7_25, rec7_26, rec7_27, rec7_28, rec7_29, rec7_30, rec7_31, rec7_32, rec7_33, rec7_34, rec7_35]

/-- The modulus of stage 7: 9240 * 86822723. -/
def M7 : Nat := 9240 * 86822723

-- Every base class has a record.
set_option maxRecDepth 400000 in
theorem data7_classes : ∀ s ∈ residualClasses, ∃ e ∈ data7, e.s = s := by
  decide

-- Every residue that is not allowed stores a progression with period 31 and
-- offset the residue.
set_option maxRecDepth 400000 in
theorem data7_cells : ∀ e ∈ data7, ∀ t < 31, e.a.getD t false = false →
    ∃ g, g ∈ e.f.getD t ([] : List Nine.Stage4Data.Prog4) ∧ g.P = 31 ∧ g.k = t := by
  decide

-- The facts of every stored face progression.
set_option maxRecDepth 400000 in
theorem data7_facts : ∀ e ∈ data7, ∀ c ∈ e.f, ∀ g ∈ c, FaceFacts 31 e.s g := by
  decide

-- The tables hold 828 allowed residues and the records store 288
-- face progressions.
set_option maxRecDepth 400000 in
theorem counts7 :
    (data7.flatMap (fun e => e.a)).count true = 828 ∧
      (data7.flatMap (fun e => e.f.flatMap id)).length = 288 := by
  decide

/-- An integer is undecided after stage 7 when it is undecided after stage
    6 and the residue of its index modulo 31 is allowed. -/
def Residual7 (n : Nat) : Prop :=
  Residual6 n ∧ InFaceTables data7 31 M7 n = true

/-- The cover of stage 7. -/
theorem reduce7 (n : Nat) (hn : 2 ≤ n) (h : ¬ Residual7 n) : Solvable n :=
  face_stage Residual6 reduce6 31 86822723 M7 (by decide) (by decide) (by decide) (by decide)
    data7 data7_classes data7_cells data7_facts n hn h

/-- A least counterexample is undecided after stage 7. -/
theorem least7 (n : Nat) (hn : 2 ≤ n) (h : ¬ Solvable n) (_hmin : ∀ m, 2 ≤ m → m < n → Solvable m) :
    Residual7 n :=
  Classical.byContradiction (fun hc => h (reduce7 n hn hc))

#print axioms data7_classes
#print axioms data7_cells
#print axioms data7_facts
#print axioms counts7
#print axioms reduce7
#print axioms least7

end Nine.Stage7
