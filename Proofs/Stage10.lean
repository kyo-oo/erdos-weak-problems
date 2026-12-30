import Proofs.Stage9

/- Stage 10: the prime 43 by faces (Proofs/Faces.lean).

   The records store 187 face progressions and the tables hold 1361
   allowed residues modulo 43. An integer is undecided after stage 10 when it
   is undecided after stage 9 and the residue of its index modulo 43 is
   allowed for its base class. Every integer at least two that is not undecided
   after stage 10 is solvable, and a least counterexample is undecided after
   stage 10. Every statement is unconditional. -/
namespace Nine.Stage10
open Nine.Fractions Nine.Straus Nine.Cover Nine.Faces Nine.Stage4Data Nine.Stage9

-- The thirty six records of the prime 43.
set_option maxRecDepth 400000 in
def rec10_0 : FaceRec :=
  { s := 1,
    a := [true, false, true, true, true, false, true, true, true, false, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true],
    f := [[], [{ f := { a := 43, cp := 1, j := 0, c := 1, twoK := 4 }, P := 43, k := 1 }], [], [], [], [{ f := { a := 215, cp := 3, j := 1, c := 6, twoK := 8 }, P := 43, k := 5 }], [], [], [], [{ f := { a := 43, cp := 11, j := 0, c := 11, twoK := 4 }, P := 43, k := 9 }], [], [{ f := { a := 11, cp := 129, j := 0, c := 129, twoK := 4 }, P := 43, k := 11 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 11, cp := 129, j := 0, c := 129, twoK := 4 }, P := 43, k := 26 }], [], [], [{ f := { a := 15, cp := 43, j := 1, c := 86, twoK := 8 }, P := 43, k := 29 }], [], [], [], [], [], [], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec10_1 : FaceRec :=
  { s := 169,
    a := [true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, false, false, true, true, true, true, true],
    f := [[], [], [], [], [], [], [], [], [{ f := { a := 11, cp := 43, j := 0, c := 43, twoK := 4 }, P := 43, k := 8 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 43, cp := 1, j := 0, c := 1, twoK := 4 }, P := 43, k := 26 }], [], [], [], [], [], [], [], [], [], [{ f := { a := 11, cp := 43, j := 0, c := 43, twoK := 4 }, P := 43, k := 36 }], [{ f := { a := 215, cp := 1, j := 2, c := 4, twoK := 8 }, P := 43, k := 37 }], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec10_2 : FaceRec :=
  { s := 289,
    a := [true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, true, false, true, true, true],
    f := [[], [], [], [], [], [], [], [{ f := { a := 43, cp := 1, j := 0, c := 1, twoK := 4 }, P := 43, k := 7 }], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 215, cp := 1, j := 2, c := 4, twoK := 8 }, P := 43, k := 18 }], [], [], [], [], [], [], [], [{ f := { a := 215, cp := 7, j := 1, c := 14, twoK := 8 }, P := 43, k := 26 }], [], [], [], [], [], [{ f := { a := 35, cp := 129, j := 0, c := 129, twoK := 4 }, P := 43, k := 32 }], [], [], [], [], [], [], [{ f := { a := 35, cp := 129, j := 0, c := 129, twoK := 4 }, P := 43, k := 39 }], [], [], []] }

set_option maxRecDepth 400000 in
def rec10_3 : FaceRec :=
  { s := 361,
    a := [true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, false, true, true, true, true, true, true, true, true],
    f := [[], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 15, cp := 43, j := 1, c := 86, twoK := 8 }, P := 43, k := 12 }], [], [], [{ f := { a := 15, cp := 43, j := 1, c := 86, twoK := 8 }, P := 43, k := 15 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 43, cp := 1, j := 0, c := 1, twoK := 4 }, P := 43, k := 30 }], [], [], [], [{ f := { a := 215, cp := 3, j := 1, c := 6, twoK := 8 }, P := 43, k := 34 }], [], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec10_4 : FaceRec :=
  { s := 529,
    a := [true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, false, true, false, false, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true],
    f := [[], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 43, cp := 1, j := 0, c := 1, twoK := 4 }, P := 43, k := 12 }], [], [], [], [], [], [], [], [{ f := { a := 43, cp := 11, j := 0, c := 11, twoK := 4 }, P := 43, k := 20 }], [], [{ f := { a := 11, cp := 129, j := 0, c := 129, twoK := 4 }, P := 43, k := 22 }], [{ f := { a := 215, cp := 1, j := 2, c := 4, twoK := 8 }, P := 43, k := 23 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 11, cp := 129, j := 0, c := 129, twoK := 4 }, P := 43, k := 37 }], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec10_5 : FaceRec :=
  { s := 841,
    a := [true, false, true, true, true, false, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true],
    f := [[], [{ f := { a := 215, cp := 3, j := 1, c := 6, twoK := 8 }, P := 43, k := 1 }], [], [], [], [{ f := { a := 215, cp := 11, j := 0, c := 11, twoK := 4 }, P := 43, k := 5 }], [{ f := { a := 215, cp := 33, j := 1, c := 66, twoK := 8 }, P := 43, k := 6 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 15, cp := 43, j := 1, c := 86, twoK := 8 }, P := 43, k := 22 }], [], [], [{ f := { a := 15, cp := 43, j := 1, c := 86, twoK := 8 }, P := 43, k := 25 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 43, cp := 1, j := 0, c := 1, twoK := 4 }, P := 43, k := 40 }], [], []] }

set_option maxRecDepth 400000 in
def rec10_6 : FaceRec :=
  { s := 961,
    a := [true, true, true, false, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true],
    f := [[], [], [], [{ f := { a := 11, cp := 43, j := 0, c := 43, twoK := 4 }, P := 43, k := 3 }], [], [], [{ f := { a := 15, cp := 43, j := 1, c := 86, twoK := 8 }, P := 43, k := 6 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 43, cp := 1, j := 0, c := 1, twoK := 4 }, P := 43, k := 21 }], [], [], [], [{ f := { a := 215, cp := 3, j := 1, c := 6, twoK := 8 }, P := 43, k := 25 }], [], [], [], [], [], [{ f := { a := 11, cp := 43, j := 0, c := 43, twoK := 4 }, P := 43, k := 31 }], [], [], [], [], [], [{ f := { a := 215, cp := 21, j := 0, c := 21, twoK := 4 }, P := 43, k := 37 }], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec10_7 : FaceRec :=
  { s := 1201,
    a := [true, true, true, true, true, true, true, true, false, true, true, false, false, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true],
    f := [[], [], [], [], [], [], [], [], [{ f := { a := 15, cp := 43, j := 1, c := 86, twoK := 8 }, P := 43, k := 8 }], [], [], [{ f := { a := 15, cp := 43, j := 1, c := 86, twoK := 8 }, P := 43, k := 11 }], [{ f := { a := 1419, cp := 5, j := 0, c := 5, twoK := 4 }, P := 43, k := 12 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 43, cp := 1, j := 0, c := 1, twoK := 4 }, P := 43, k := 26 }], [], [], [], [{ f := { a := 215, cp := 3, j := 1, c := 6, twoK := 8 }, P := 43, k := 30 }], [], [], [], [], [], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec10_8 : FaceRec :=
  { s := 1369,
    a := [true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, false, false, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true],
    f := [[], [], [], [], [], [], [], [], [{ f := { a := 43, cp := 1, j := 0, c := 1, twoK := 4 }, P := 43, k := 8 }], [], [], [], [], [], [], [], [], [], [{ f := { a := 11, cp := 645, j := 0, c := 645, twoK := 4 }, P := 43, k := 18 }], [{ f := { a := 215, cp := 1, j := 2, c := 4, twoK := 8 }, P := 43, k := 19 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 11, cp := 645, j := 0, c := 645, twoK := 4 }, P := 43, k := 33 }], [], [], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec10_9 : FaceRec :=
  { s := 1681,
    a := [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, false, true, true],
    f := [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 15, cp := 43, j := 1, c := 86, twoK := 8 }, P := 43, k := 18 }], [], [], [{ f := { a := 15, cp := 43, j := 1, c := 86, twoK := 8 }, P := 43, k := 21 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 43, cp := 1, j := 0, c := 1, twoK := 4 }, P := 43, k := 36 }], [], [], [], [{ f := { a := 215, cp := 3, j := 1, c := 6, twoK := 8 }, P := 43, k := 40 }], [], []] }

set_option maxRecDepth 400000 in
def rec10_10 : FaceRec :=
  { s := 1849,
    a := [false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, false, true, false, false, true, true, true, true, true, true, true, true, true, true, true, true, true],
    f := [[{ f := { a := 11, cp := 129, j := 0, c := 129, twoK := 4 }, P := 43, k := 0 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 43, cp := 1, j := 0, c := 1, twoK := 4 }, P := 43, k := 18 }], [], [], [], [], [], [], [], [{ f := { a := 43, cp := 11, j := 0, c := 11, twoK := 4 }, P := 43, k := 26 }], [], [{ f := { a := 11, cp := 129, j := 0, c := 129, twoK := 4 }, P := 43, k := 28 }], [{ f := { a := 215, cp := 1, j := 2, c := 4, twoK := 8 }, P := 43, k := 29 }], [], [], [], [], [], [], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec10_11 : FaceRec :=
  { s := 2041,
    a := [true, true, true, true, false, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true],
    f := [[], [], [], [], [{ f := { a := 15, cp := 43, j := 1, c := 86, twoK := 8 }, P := 43, k := 4 }], [], [], [{ f := { a := 15, cp := 43, j := 1, c := 86, twoK := 8 }, P := 43, k := 7 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 43, cp := 1, j := 0, c := 1, twoK := 4 }, P := 43, k := 22 }], [], [], [], [{ f := { a := 215, cp := 3, j := 1, c := 6, twoK := 8 }, P := 43, k := 26 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec10_12 : FaceRec :=
  { s := 2209,
    a := [true, true, true, true, false, true, true, true, false, true, true, true, true, true, false, false, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true],
    f := [[], [], [], [], [{ f := { a := 43, cp := 1, j := 0, c := 1, twoK := 4 }, P := 43, k := 4 }], [], [], [], [{ f := { a := 3311, cp := 3, j := 1, c := 6, twoK := 8 }, P := 43, k := 8 }], [], [], [], [], [], [{ f := { a := 11, cp := 215, j := 0, c := 215, twoK := 4 }, P := 43, k := 14 }], [{ f := { a := 215, cp := 1, j := 2, c := 4, twoK := 8 }, P := 43, k := 15 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 11, cp := 215, j := 0, c := 215, twoK := 4 }, P := 43, k := 29 }], [], [], [], [], [], [], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec10_13 : FaceRec :=
  { s := 2521,
    a := [true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, false, false, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, false, true, true, true, true, true, true],
    f := [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 15, cp := 43, j := 1, c := 86, twoK := 8 }, P := 43, k := 14 }], [], [], [{ f := { a := 15, cp := 43, j := 1, c := 86, twoK := 8 }, P := 43, k := 17 }], [{ f := { a := 1419, cp := 5, j := 0, c := 5, twoK := 4 }, P := 43, k := 18 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 43, cp := 1, j := 0, c := 1, twoK := 4 }, P := 43, k := 32 }], [], [], [], [{ f := { a := 215, cp := 3, j := 1, c := 6, twoK := 8 }, P := 43, k := 36 }], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec10_14 : FaceRec :=
  { s := 2641,
    a := [true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, false, true, true, true, false, true, false, true, true, true, true, true, false, true, true, true, true, true, true, true, true, false, true, true, false, true],
    f := [[], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 43, cp := 1, j := 0, c := 1, twoK := 4 }, P := 43, k := 13 }], [], [], [], [{ f := { a := 215, cp := 3, j := 1, c := 6, twoK := 8 }, P := 43, k := 17 }], [], [], [], [{ f := { a := 43, cp := 11, j := 0, c := 11, twoK := 4 }, P := 43, k := 21 }], [], [{ f := { a := 11, cp := 129, j := 0, c := 129, twoK := 4 }, P := 43, k := 23 }], [], [], [], [], [], [{ f := { a := 215, cp := 21, j := 0, c := 21, twoK := 4 }, P := 43, k := 29 }], [], [], [], [], [], [], [], [], [{ f := { a := 11, cp := 129, j := 0, c := 129, twoK := 4 }, P := 43, k := 38 }], [], [], [{ f := { a := 15, cp := 43, j := 1, c := 86, twoK := 8 }, P := 43, k := 41 }], []] }

set_option maxRecDepth 400000 in
def rec10_15 : FaceRec :=
  { s := 2689,
    a := [true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, false, false, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true],
    f := [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 43, cp := 1, j := 0, c := 1, twoK := 4 }, P := 43, k := 14 }], [], [], [], [], [], [], [], [], [], [{ f := { a := 11, cp := 645, j := 0, c := 645, twoK := 4 }, P := 43, k := 24 }], [{ f := { a := 215, cp := 1, j := 2, c := 4, twoK := 8 }, P := 43, k := 25 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 11, cp := 645, j := 0, c := 645, twoK := 4 }, P := 43, k := 39 }], [], [], []] }

set_option maxRecDepth 400000 in
def rec10_16 : FaceRec :=
  { s := 2809,
    a := [true, true, true, true, true, false, false, true, true, true, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, true, false, false, true, true, true, true, true, true, true, true, true, false, true, true, true, true],
    f := [[], [], [], [], [], [{ f := { a := 11, cp := 43, j := 0, c := 43, twoK := 4 }, P := 43, k := 5 }], [{ f := { a := 215, cp := 1, j := 2, c := 4, twoK := 8 }, P := 43, k := 6 }], [], [], [], [], [], [], [], [{ f := { a := 215, cp := 7, j := 1, c := 14, twoK := 8 }, P := 43, k := 14 }], [], [], [], [], [], [{ f := { a := 11, cp := 43, j := 0, c := 43, twoK := 4 }, P := 43, k := 20 }], [], [], [], [], [], [], [{ f := { a := 35, cp := 129, j := 0, c := 129, twoK := 4 }, P := 43, k := 27 }], [{ f := { a := 3311, cp := 5, j := 1, c := 10, twoK := 8 }, P := 43, k := 28 }], [], [], [], [], [], [], [], [], [], [{ f := { a := 43, cp := 1, j := 0, c := 1, twoK := 4 }, P := 43, k := 38 }], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec10_17 : FaceRec :=
  { s := 3361,
    a := [true, true, true, true, true, true, true, true, true, true, false, true, true, false, true, true, true, true, true, true, true, false, true, true, true, true, true, true, false, true, true, true, false, true, true, true, true, true, true, true, true, true, true],
    f := [[], [], [], [], [], [], [], [], [], [], [{ f := { a := 15, cp := 43, j := 1, c := 86, twoK := 8 }, P := 43, k := 10 }], [], [], [{ f := { a := 15, cp := 43, j := 1, c := 86, twoK := 8 }, P := 43, k := 13 }], [], [], [], [], [], [], [], [{ f := { a := 55, cp := 301, j := 0, c := 301, twoK := 4 }, P := 43, k := 21 }], [], [], [], [], [], [], [{ f := { a := 43, cp := 1, j := 0, c := 1, twoK := 4 }, P := 43, k := 28 }], [], [], [], [{ f := { a := 215, cp := 3, j := 1, c := 6, twoK := 8 }, P := 43, k := 32 }], [], [], [], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec10_18 : FaceRec :=
  { s := 3481,
    a := [true, true, true, true, true, true, true, true, true, false, true, true, true, false, true, true, true, false, false, true, true, false, true, true, true, false, true, true, true, true, true, true, true, true, false, true, true, false, true, true, true, true, true],
    f := [[], [], [], [], [], [], [], [], [], [{ f := { a := 43, cp := 1, j := 0, c := 1, twoK := 4 }, P := 43, k := 9 }], [], [], [], [{ f := { a := 215, cp := 3, j := 1, c := 6, twoK := 8 }, P := 43, k := 13 }], [], [], [], [{ f := { a := 215, cp := 11, j := 0, c := 11, twoK := 4 }, P := 43, k := 17 }], [{ f := { a := 215, cp := 33, j := 1, c := 66, twoK := 8 }, P := 43, k := 18 }], [], [], [{ f := { a := 215, cp := 231, j := 0, c := 231, twoK := 4 }, P := 43, k := 21 }], [], [], [], [{ f := { a := 215, cp := 21, j := 0, c := 21, twoK := 4 }, P := 43, k := 25 }], [], [], [], [], [], [], [], [], [{ f := { a := 15, cp := 43, j := 1, c := 86, twoK := 8 }, P := 43, k := 34 }], [], [], [{ f := { a := 15, cp := 43, j := 1, c := 86, twoK := 8 }, P := 43, k := 37 }], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec10_19 : FaceRec :=
  { s := 3529,
    a := [true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, false, false, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, false],
    f := [[], [], [], [], [], [], [], [], [], [], [{ f := { a := 43, cp := 1, j := 0, c := 1, twoK := 4 }, P := 43, k := 10 }], [], [], [], [], [], [], [], [], [], [{ f := { a := 11, cp := 215, j := 0, c := 215, twoK := 4 }, P := 43, k := 20 }], [{ f := { a := 215, cp := 1, j := 2, c := 4, twoK := 8 }, P := 43, k := 21 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 11, cp := 215, j := 0, c := 215, twoK := 4 }, P := 43, k := 35 }], [], [], [], [], [], [], [{ f := { a := 35, cp := 1419, j := 0, c := 1419, twoK := 4 }, P := 43, k := 42 }]] }

set_option maxRecDepth 400000 in
def rec10_20 : FaceRec :=
  { s := 3721,
    a := [true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, false],
    f := [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 43, cp := 1, j := 0, c := 1, twoK := 4 }, P := 43, k := 14 }], [], [], [], [{ f := { a := 215, cp := 3, j := 1, c := 6, twoK := 8 }, P := 43, k := 18 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 15, cp := 43, j := 1, c := 86, twoK := 8 }, P := 43, k := 39 }], [], [], [{ f := { a := 15, cp := 43, j := 1, c := 86, twoK := 8 }, P := 43, k := 42 }]] }

set_option maxRecDepth 400000 in
def rec10_21 : FaceRec :=
  { s := 4321,
    a := [true, true, true, true, true, false, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, false, true, true, false, true, true, true, true, true, true, true, true, true],
    f := [[], [], [], [], [], [{ f := { a := 43, cp := 1, j := 0, c := 1, twoK := 4 }, P := 43, k := 5 }], [], [], [], [{ f := { a := 215, cp := 3, j := 1, c := 6, twoK := 8 }, P := 43, k := 9 }], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 215, cp := 21, j := 0, c := 21, twoK := 4 }, P := 43, k := 21 }], [], [], [], [], [], [], [], [], [{ f := { a := 15, cp := 43, j := 1, c := 86, twoK := 8 }, P := 43, k := 30 }], [], [], [{ f := { a := 15, cp := 43, j := 1, c := 86, twoK := 8 }, P := 43, k := 33 }], [], [], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec10_22 : FaceRec :=
  { s := 4489,
    a := [true, true, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, false, true, false, false, true],
    f := [[], [], [], [], [], [], [{ f := { a := 215, cp := 7, j := 1, c := 14, twoK := 8 }, P := 43, k := 6 }], [], [], [], [], [], [{ f := { a := 11, cp := 129, j := 0, c := 129, twoK := 4 }, P := 43, k := 12 }], [], [], [], [], [], [], [{ f := { a := 35, cp := 129, j := 0, c := 129, twoK := 4 }, P := 43, k := 19 }], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 43, cp := 1, j := 0, c := 1, twoK := 4 }, P := 43, k := 30 }], [], [], [], [], [], [], [], [{ f := { a := 43, cp := 11, j := 0, c := 11, twoK := 4 }, P := 43, k := 38 }], [], [{ f := { a := 11, cp := 129, j := 0, c := 129, twoK := 4 }, P := 43, k := 40 }], [{ f := { a := 215, cp := 1, j := 2, c := 4, twoK := 8 }, P := 43, k := 41 }], []] }

set_option maxRecDepth 400000 in
def rec10_23 : FaceRec :=
  { s := 5041,
    a := [true, true, false, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true],
    f := [[], [], [{ f := { a := 15, cp := 43, j := 1, c := 86, twoK := 8 }, P := 43, k := 2 }], [], [], [{ f := { a := 15, cp := 43, j := 1, c := 86, twoK := 8 }, P := 43, k := 5 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 43, cp := 1, j := 0, c := 1, twoK := 4 }, P := 43, k := 20 }], [], [], [], [{ f := { a := 215, cp := 3, j := 1, c := 6, twoK := 8 }, P := 43, k := 24 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec10_24 : FaceRec :=
  { s := 5161,
    a := [true, false, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, false, true, true, false, false, true, true, true, true, true, true, true, true, true, true, true, true],
    f := [[], [{ f := { a := 43, cp := 1, j := 0, c := 1, twoK := 4 }, P := 43, k := 1 }], [], [], [], [{ f := { a := 215, cp := 3, j := 1, c := 6, twoK := 8 }, P := 43, k := 5 }], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 215, cp := 21, j := 0, c := 21, twoK := 4 }, P := 43, k := 17 }], [], [], [], [], [], [], [], [], [{ f := { a := 15, cp := 43, j := 1, c := 86, twoK := 8 }, P := 43, k := 26 }], [], [], [{ f := { a := 15, cp := 43, j := 1, c := 86, twoK := 8 }, P := 43, k := 29 }], [{ f := { a := 1419, cp := 5, j := 0, c := 5, twoK := 4 }, P := 43, k := 30 }], [], [], [], [], [], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec10_25 : FaceRec :=
  { s := 5329,
    a := [true, true, false, true, true, true, true, true, false, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, false, true, false, true, true, true, true, true, true, true, false, false, true, true, true, true, false],
    f := [[], [], [{ f := { a := 215, cp := 7, j := 1, c := 14, twoK := 8 }, P := 43, k := 2 }], [], [], [], [], [], [{ f := { a := 11, cp := 645, j := 0, c := 645, twoK := 4 }, P := 43, k := 8 }], [], [], [], [], [], [], [{ f := { a := 35, cp := 129, j := 0, c := 129, twoK := 4 }, P := 43, k := 15 }], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 43, cp := 1, j := 0, c := 1, twoK := 4 }, P := 43, k := 26 }], [], [{ f := { a := 215, cp := 77, j := 1, c := 154, twoK := 8 }, P := 43, k := 28 }], [], [], [], [], [], [], [], [{ f := { a := 11, cp := 645, j := 0, c := 645, twoK := 4 }, P := 43, k := 36 }], [{ f := { a := 215, cp := 1, j := 2, c := 4, twoK := 8 }, P := 43, k := 37 }], [], [], [], [], [{ f := { a := 215, cp := 231, j := 2, c := 924, twoK := 8 }, P := 43, k := 42 }]] }

set_option maxRecDepth 400000 in
def rec10_26 : FaceRec :=
  { s := 5569,
    a := [true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, false],
    f := [[], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 43, cp := 43, j := 0, c := 43, twoK := 4 }, P := 43, k := 13 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 43, cp := 1, j := 0, c := 1, twoK := 4 }, P := 43, k := 31 }], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 215, cp := 1, j := 2, c := 4, twoK := 8 }, P := 43, k := 42 }]] }

set_option maxRecDepth 400000 in
def rec10_27 : FaceRec :=
  { s := 6001,
    a := [true, false, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, false, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true],
    f := [[], [{ f := { a := 215, cp := 3, j := 1, c := 6, twoK := 8 }, P := 43, k := 1 }], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 215, cp := 21, j := 0, c := 21, twoK := 4 }, P := 43, k := 13 }], [], [], [], [], [], [], [], [], [{ f := { a := 15, cp := 43, j := 1, c := 86, twoK := 8 }, P := 43, k := 22 }], [], [], [{ f := { a := 15, cp := 43, j := 1, c := 86, twoK := 8 }, P := 43, k := 25 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 43, cp := 1, j := 0, c := 1, twoK := 4 }, P := 43, k := 40 }], [], []] }

set_option maxRecDepth 400000 in
def rec10_28 : FaceRec :=
  { s := 6169,
    a := [true, true, true, true, false, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, false, false, true, true, true, true, true, true, true, false, true],
    f := [[], [], [], [], [{ f := { a := 11, cp := 215, j := 0, c := 215, twoK := 4 }, P := 43, k := 4 }], [], [], [], [], [], [], [{ f := { a := 35, cp := 129, j := 0, c := 129, twoK := 4 }, P := 43, k := 11 }], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 43, cp := 1, j := 0, c := 1, twoK := 4 }, P := 43, k := 22 }], [], [], [], [], [], [], [], [], [], [{ f := { a := 11, cp := 215, j := 0, c := 215, twoK := 4 }, P := 43, k := 32 }], [{ f := { a := 215, cp := 1, j := 2, c := 4, twoK := 8 }, P := 43, k := 33 }], [], [], [], [], [], [], [], [{ f := { a := 215, cp := 7, j := 1, c := 14, twoK := 8 }, P := 43, k := 41 }], []] }

set_option maxRecDepth 400000 in
def rec10_29 : FaceRec :=
  { s := 6241,
    a := [true, true, false, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true],
    f := [[], [], [{ f := { a := 43, cp := 1, j := 0, c := 1, twoK := 4 }, P := 43, k := 2 }], [], [], [], [{ f := { a := 215, cp := 3, j := 1, c := 6, twoK := 8 }, P := 43, k := 6 }], [], [], [], [], [], [{ f := { a := 11, cp := 43, j := 0, c := 43, twoK := 4 }, P := 43, k := 12 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 11, cp := 43, j := 0, c := 43, twoK := 4 }, P := 43, k := 27 }], [], [], [{ f := { a := 15, cp := 43, j := 1, c := 86, twoK := 8 }, P := 43, k := 30 }], [], [], [], [], [], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec10_30 : FaceRec :=
  { s := 6889,
    a := [true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true],
    f := [[], [], [], [], [], [{ f := { a := 215, cp := 1, j := 2, c := 4, twoK := 8 }, P := 43, k := 5 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 43, cp := 43, j := 0, c := 43, twoK := 4 }, P := 43, k := 19 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 43, cp := 1, j := 0, c := 1, twoK := 4 }, P := 43, k := 37 }], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec10_31 : FaceRec :=
  { s := 7561,
    a := [true, true, true, true, true, true, true, true, false, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, false, true, true, true, true, true, true],
    f := [[], [], [], [], [], [], [], [], [{ f := { a := 43, cp := 1, j := 0, c := 1, twoK := 4 }, P := 43, k := 8 }], [], [], [], [{ f := { a := 215, cp := 3, j := 1, c := 6, twoK := 8 }, P := 43, k := 12 }], [], [], [], [], [], [{ f := { a := 11, cp := 43, j := 0, c := 43, twoK := 4 }, P := 43, k := 18 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 11, cp := 43, j := 0, c := 43, twoK := 4 }, P := 43, k := 33 }], [], [], [{ f := { a := 15, cp := 43, j := 1, c := 86, twoK := 8 }, P := 43, k := 36 }], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec10_32 : FaceRec :=
  { s := 7681,
    a := [true, true, true, true, true, false, true, true, true, true, true, true, true, true, false, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, false, true, true, true, true, true, false],
    f := [[], [], [], [], [], [{ f := { a := 215, cp := 21, j := 0, c := 21, twoK := 4 }, P := 43, k := 5 }], [], [], [], [], [], [], [], [], [{ f := { a := 15, cp := 43, j := 1, c := 86, twoK := 8 }, P := 43, k := 14 }], [], [], [{ f := { a := 15, cp := 43, j := 1, c := 86, twoK := 8 }, P := 43, k := 17 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 43, cp := 1, j := 0, c := 1, twoK := 4 }, P := 43, k := 32 }], [], [], [], [{ f := { a := 215, cp := 3, j := 1, c := 6, twoK := 8 }, P := 43, k := 36 }], [], [], [], [], [], [{ f := { a := 1419, cp := 35, j := 0, c := 35, twoK := 4 }, P := 43, k := 42 }]] }

set_option maxRecDepth 400000 in
def rec10_33 : FaceRec :=
  { s := 7921,
    a := [true, true, false, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, false, true],
    f := [[], [], [{ f := { a := 43, cp := 11, j := 0, c := 11, twoK := 4 }, P := 43, k := 2 }], [], [{ f := { a := 11, cp := 129, j := 0, c := 129, twoK := 4 }, P := 43, k := 4 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 11, cp := 129, j := 0, c := 129, twoK := 4 }, P := 43, k := 19 }], [], [], [{ f := { a := 15, cp := 43, j := 1, c := 86, twoK := 8 }, P := 43, k := 22 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 43, cp := 1, j := 0, c := 1, twoK := 4 }, P := 43, k := 37 }], [], [], [], [{ f := { a := 215, cp := 3, j := 1, c := 6, twoK := 8 }, P := 43, k := 41 }], []] }

set_option maxRecDepth 400000 in
def rec10_34 : FaceRec :=
  { s := 8089,
    a := [true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, false, false, true, true, true, true, true, true, true, true, true, true, true, true],
    f := [[], [{ f := { a := 11, cp := 43, j := 0, c := 43, twoK := 4 }, P := 43, k := 1 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 43, cp := 1, j := 0, c := 1, twoK := 4 }, P := 43, k := 19 }], [], [], [], [], [], [], [], [], [], [{ f := { a := 11, cp := 43, j := 0, c := 43, twoK := 4 }, P := 43, k := 29 }], [{ f := { a := 215, cp := 1, j := 2, c := 4, twoK := 8 }, P := 43, k := 30 }], [], [], [], [], [], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec10_35 : FaceRec :=
  { s := 8761,
    a := [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, false, true, true, true, false, false],
    f := [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 15, cp := 43, j := 1, c := 86, twoK := 8 }, P := 43, k := 15 }], [], [], [{ f := { a := 15, cp := 43, j := 1, c := 86, twoK := 8 }, P := 43, k := 18 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 43, cp := 1, j := 0, c := 1, twoK := 4 }, P := 43, k := 33 }], [], [], [], [{ f := { a := 215, cp := 3, j := 1, c := 6, twoK := 8 }, P := 43, k := 37 }], [], [], [], [{ f := { a := 215, cp := 11, j := 0, c := 11, twoK := 4 }, P := 43, k := 41 }], [{ f := { a := 215, cp := 33, j := 1, c := 66, twoK := 8 }, P := 43, k := 42 }]] }

/-- The thirty six records of the prime 43. -/
def data10 : List FaceRec :=
  [rec10_0, rec10_1, rec10_2, rec10_3, rec10_4, rec10_5, rec10_6, rec10_7, rec10_8, rec10_9, rec10_10, rec10_11, rec10_12, rec10_13, rec10_14, rec10_15, rec10_16, rec10_17, rec10_18, rec10_19, rec10_20, rec10_21, rec10_22, rec10_23, rec10_24, rec10_25, rec10_26, rec10_27, rec10_28, rec10_29, rec10_30, rec10_31, rec10_32, rec10_33, rec10_34, rec10_35]

/-- The modulus of stage 10: 9240 * 5663533044013. -/
def M10 : Nat := 9240 * 5663533044013

-- Every base class has a record.
set_option maxRecDepth 400000 in
theorem data10_classes : ∀ s ∈ residualClasses, ∃ e ∈ data10, e.s = s := by
  decide

-- Every residue that is not allowed stores a progression with period 43 and
-- offset the residue.
set_option maxRecDepth 400000 in
theorem data10_cells : ∀ e ∈ data10, ∀ t < 43, e.a.getD t false = false →
    ∃ g, g ∈ e.f.getD t ([] : List Nine.Stage4Data.Prog4) ∧ g.P = 43 ∧ g.k = t := by
  decide

-- The facts of every stored face progression.
set_option maxRecDepth 400000 in
theorem data10_facts : ∀ e ∈ data10, ∀ c ∈ e.f, ∀ g ∈ c, FaceFacts 43 e.s g := by
  decide

-- The tables hold 1361 allowed residues and the records store 187
-- face progressions.
set_option maxRecDepth 400000 in
theorem counts10 :
    (data10.flatMap (fun e => e.a)).count true = 1361 ∧
      (data10.flatMap (fun e => e.f.flatMap id)).length = 187 := by
  decide

/-- An integer is undecided after stage 10 when it is undecided after stage
    9 and the residue of its index modulo 43 is allowed. -/
def Residual10 (n : Nat) : Prop :=
  Residual9 n ∧ InFaceTables data10 43 M10 n = true

/-- The cover of stage 10. -/
theorem reduce10 (n : Nat) (hn : 2 ≤ n) (h : ¬ Residual10 n) : Solvable n :=
  face_stage Residual9 reduce9 43 5663533044013 M10 (by decide) (by decide) (by decide) (by decide)
    data10 data10_classes data10_cells data10_facts n hn h

/-- A least counterexample is undecided after stage 10. -/
theorem least10 (n : Nat) (hn : 2 ≤ n) (h : ¬ Solvable n) (_hmin : ∀ m, 2 ≤ m → m < n → Solvable m) :
    Residual10 n :=
  Classical.byContradiction (fun hc => h (reduce10 n hn hc))

#print axioms data10_classes
#print axioms data10_cells
#print axioms data10_facts
#print axioms counts10
#print axioms reduce10
#print axioms least10

end Nine.Stage10
