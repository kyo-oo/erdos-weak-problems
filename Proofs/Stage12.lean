import Proofs.Stage11

/- Stage 12: the prime 53 by faces (Proofs/Faces.lean).

   The records store 211 face progressions and the tables hold 1697
   allowed residues modulo 53. An integer is undecided after stage 12 when it
   is undecided after stage 11 and the residue of its index modulo 53 is
   allowed for its base class. Every integer at least two that is not undecided
   after stage 12 is solvable, and a least counterexample is undecided after
   stage 12. Every statement is unconditional. -/
namespace Nine.Stage12
open Nine.Fractions Nine.Straus Nine.Cover Nine.Faces Nine.Stage4Data Nine.Stage11

-- The thirty six records of the prime 53.
set_option maxRecDepth 400000 in
def rec12_0 : FaceRec :=
  { s := 1,
    a := [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, false, false, true, true, true, true, true, false, true, true],
    f := [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 159, cp := 5, j := 2, c := 20, twoK := 8 }, P := 53, k := 22 }], [], [], [], [{ f := { a := 159, cp := 1, j := 1, c := 2, twoK := 8 }, P := 53, k := 26 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 53, j := 0, c := 53, twoK := 4 }, P := 53, k := 41 }], [], [{ f := { a := 159, cp := 5, j := 0, c := 5, twoK := 4 }, P := 53, k := 43 }], [{ f := { a := 55, cp := 371, j := 0, c := 371, twoK := 4 }, P := 53, k := 44 }], [], [], [], [], [], [{ f := { a := 3, cp := 53, j := 0, c := 53, twoK := 4 }, P := 53, k := 50 }], [], []] }

set_option maxRecDepth 400000 in
def rec12_1 : FaceRec :=
  { s := 169,
    a := [true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, false, false, true, true, true, true, true, false, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false],
    f := [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 53, j := 0, c := 53, twoK := 4 }, P := 53, k := 14 }], [], [{ f := { a := 371, cp := 5, j := 0, c := 5, twoK := 4 }, P := 53, k := 16 }], [{ f := { a := 55, cp := 371, j := 2, c := 1484, twoK := 8 }, P := 53, k := 17 }], [], [], [], [], [], [{ f := { a := 3, cp := 53, j := 0, c := 53, twoK := 4 }, P := 53, k := 23 }], [{ f := { a := 35, cp := 159, j := 0, c := 159, twoK := 4 }, P := 53, k := 24 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 159, cp := 1, j := 1, c := 2, twoK := 8 }, P := 53, k := 52 }]] }

set_option maxRecDepth 400000 in
def rec12_2 : FaceRec :=
  { s := 289,
    a := [true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true],
    f := [[], [], [], [], [], [], [], [], [], [], [{ f := { a := 159, cp := 1, j := 1, c := 2, twoK := 8 }, P := 53, k := 10 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 53, j := 0, c := 53, twoK := 4 }, P := 53, k := 25 }], [], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 53, j := 0, c := 53, twoK := 4 }, P := 53, k := 34 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 371, cp := 3, j := 0, c := 3, twoK := 4 }, P := 53, k := 51 }], []] }

set_option maxRecDepth 400000 in
def rec12_3 : FaceRec :=
  { s := 361,
    a := [true, true, false, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, false, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true],
    f := [[], [], [{ f := { a := 159, cp := 5, j := 2, c := 20, twoK := 8 }, P := 53, k := 2 }], [], [], [], [{ f := { a := 159, cp := 1, j := 1, c := 2, twoK := 8 }, P := 53, k := 6 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 53, j := 0, c := 53, twoK := 4 }, P := 53, k := 21 }], [], [{ f := { a := 159, cp := 5, j := 0, c := 5, twoK := 4 }, P := 53, k := 23 }], [], [], [], [], [], [], [{ f := { a := 3, cp := 53, j := 0, c := 53, twoK := 4 }, P := 53, k := 30 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec12_4 : FaceRec :=
  { s := 529,
    a := [true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true],
    f := [[], [], [], [{ f := { a := 3, cp := 53, j := 0, c := 53, twoK := 4 }, P := 53, k := 3 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 159, cp := 1, j := 1, c := 2, twoK := 8 }, P := 53, k := 32 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 53, j := 0, c := 53, twoK := 4 }, P := 53, k := 47 }], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec12_5 : FaceRec :=
  { s := 841,
    a := [true, true, true, true, true, true, true, true, true, true, true, true, false, true, false, false, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, false, true, true],
    f := [[], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 53, j := 0, c := 53, twoK := 4 }, P := 53, k := 12 }], [], [{ f := { a := 159, cp := 5, j := 0, c := 5, twoK := 4 }, P := 53, k := 14 }], [{ f := { a := 55, cp := 53, j := 1, c := 106, twoK := 8 }, P := 53, k := 15 }], [], [], [], [], [], [{ f := { a := 3, cp := 53, j := 0, c := 53, twoK := 4 }, P := 53, k := 21 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 159, cp := 5, j := 2, c := 20, twoK := 8 }, P := 53, k := 46 }], [], [], [], [{ f := { a := 159, cp := 1, j := 1, c := 2, twoK := 8 }, P := 53, k := 50 }], [], []] }

set_option maxRecDepth 400000 in
def rec12_6 : FaceRec :=
  { s := 961,
    a := [true, true, true, true, false, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, false, true, true, true, true, true, true, false, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, false, false, true, true, true],
    f := [[], [], [], [], [{ f := { a := 159, cp := 5, j := 2, c := 20, twoK := 8 }, P := 53, k := 4 }], [], [], [], [{ f := { a := 159, cp := 1, j := 1, c := 2, twoK := 8 }, P := 53, k := 8 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 53, j := 0, c := 53, twoK := 4 }, P := 53, k := 23 }], [], [{ f := { a := 159, cp := 5, j := 0, c := 5, twoK := 4 }, P := 53, k := 25 }], [], [], [], [], [], [], [{ f := { a := 3, cp := 53, j := 0, c := 53, twoK := 4 }, P := 53, k := 32 }], [], [], [], [{ f := { a := 159, cp := 35, j := 0, c := 35, twoK := 4 }, P := 53, k := 36 }], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 159, cp := 35, j := 2, c := 140, twoK := 8 }, P := 53, k := 48 }], [{ f := { a := 371, cp := 3, j := 0, c := 3, twoK := 4 }, P := 53, k := 49 }], [], [], []] }

set_option maxRecDepth 400000 in
def rec12_7 : FaceRec :=
  { s := 1201,
    a := [true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, false, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, false, true, true, true, true, true],
    f := [[], [{ f := { a := 3, cp := 53, j := 0, c := 53, twoK := 4 }, P := 53, k := 1 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 11, cp := 159, j := 0, c := 159, twoK := 4 }, P := 53, k := 21 }], [], [], [], [], [{ f := { a := 159, cp := 5, j := 2, c := 20, twoK := 8 }, P := 53, k := 26 }], [], [], [], [{ f := { a := 159, cp := 1, j := 1, c := 2, twoK := 8 }, P := 53, k := 30 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 53, j := 0, c := 53, twoK := 4 }, P := 53, k := 45 }], [], [{ f := { a := 159, cp := 5, j := 0, c := 5, twoK := 4 }, P := 53, k := 47 }], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec12_8 : FaceRec :=
  { s := 1369,
    a := [true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true],
    f := [[], [], [], [{ f := { a := 159, cp := 1, j := 1, c := 2, twoK := 8 }, P := 53, k := 3 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 53, j := 0, c := 53, twoK := 4 }, P := 53, k := 18 }], [], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 53, j := 0, c := 53, twoK := 4 }, P := 53, k := 27 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec12_9 : FaceRec :=
  { s := 1681,
    a := [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, false, true, true, true, true, true, true, false, true, true, true, true, true, true, true],
    f := [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 159, cp := 5, j := 2, c := 20, twoK := 8 }, P := 53, k := 17 }], [], [], [], [{ f := { a := 159, cp := 1, j := 1, c := 2, twoK := 8 }, P := 53, k := 21 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 53, j := 0, c := 53, twoK := 4 }, P := 53, k := 36 }], [], [{ f := { a := 159, cp := 5, j := 0, c := 5, twoK := 4 }, P := 53, k := 38 }], [], [], [], [], [], [], [{ f := { a := 3, cp := 53, j := 0, c := 53, twoK := 4 }, P := 53, k := 45 }], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec12_10 : FaceRec :=
  { s := 1849,
    a := [true, true, true, true, true, true, true, true, true, false, true, false, true, true, true, true, true, true, false, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true],
    f := [[], [], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 53, j := 0, c := 53, twoK := 4 }, P := 53, k := 9 }], [], [{ f := { a := 371, cp := 5, j := 0, c := 5, twoK := 4 }, P := 53, k := 11 }], [], [], [], [], [], [], [{ f := { a := 3, cp := 53, j := 0, c := 53, twoK := 4 }, P := 53, k := 18 }], [{ f := { a := 35, cp := 159, j := 0, c := 159, twoK := 4 }, P := 53, k := 19 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 159, cp := 1, j := 1, c := 2, twoK := 8 }, P := 53, k := 47 }], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec12_11 : FaceRec :=
  { s := 2041,
    a := [true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, false, true, true, true, true, true, true, false, true, false, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, false],
    f := [[], [{ f := { a := 159, cp := 1, j := 1, c := 2, twoK := 8 }, P := 53, k := 1 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 53, j := 0, c := 53, twoK := 4 }, P := 53, k := 16 }], [], [{ f := { a := 159, cp := 5, j := 0, c := 5, twoK := 4 }, P := 53, k := 18 }], [], [], [], [], [], [], [{ f := { a := 3, cp := 53, j := 0, c := 53, twoK := 4 }, P := 53, k := 25 }], [], [{ f := { a := 159, cp := 11, j := 2, c := 44, twoK := 8 }, P := 53, k := 27 }], [], [], [{ f := { a := 159, cp := 55, j := 1, c := 110, twoK := 8 }, P := 53, k := 30 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 159, cp := 5, j := 2, c := 20, twoK := 8 }, P := 53, k := 50 }], [], [{ f := { a := 159, cp := 11, j := 0, c := 11, twoK := 4 }, P := 53, k := 52 }]] }

set_option maxRecDepth 400000 in
def rec12_12 : FaceRec :=
  { s := 2209,
    a := [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, false, false],
    f := [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 159, cp := 1, j := 1, c := 2, twoK := 8 }, P := 53, k := 27 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 53, j := 0, c := 53, twoK := 4 }, P := 53, k := 42 }], [], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 53, j := 0, c := 53, twoK := 4 }, P := 53, k := 51 }], [{ f := { a := 35, cp := 1749, j := 0, c := 1749, twoK := 4 }, P := 53, k := 52 }]] }

set_option maxRecDepth 400000 in
def rec12_13 : FaceRec :=
  { s := 2521,
    a := [true, true, true, true, true, true, true, false, true, false, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, false, true, true, true, false, true, true, true, true, true, true, true],
    f := [[], [], [], [], [], [], [], [{ f := { a := 3, cp := 53, j := 0, c := 53, twoK := 4 }, P := 53, k := 7 }], [], [{ f := { a := 159, cp := 5, j := 0, c := 5, twoK := 4 }, P := 53, k := 9 }], [], [], [], [], [], [], [{ f := { a := 3, cp := 53, j := 0, c := 53, twoK := 4 }, P := 53, k := 16 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 11, cp := 159, j := 0, c := 159, twoK := 4 }, P := 53, k := 36 }], [], [], [], [], [{ f := { a := 159, cp := 5, j := 2, c := 20, twoK := 8 }, P := 53, k := 41 }], [], [], [], [{ f := { a := 159, cp := 1, j := 1, c := 2, twoK := 8 }, P := 53, k := 45 }], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec12_14 : FaceRec :=
  { s := 2641,
    a := [true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, false, true, true, true, true, true, true, false, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, false, false, true, true, true, true, true, true, true, false],
    f := [[], [], [], [{ f := { a := 159, cp := 1, j := 1, c := 2, twoK := 8 }, P := 53, k := 3 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 53, j := 0, c := 53, twoK := 4 }, P := 53, k := 18 }], [], [{ f := { a := 159, cp := 5, j := 0, c := 5, twoK := 4 }, P := 53, k := 20 }], [], [], [], [], [], [], [{ f := { a := 3, cp := 53, j := 0, c := 53, twoK := 4 }, P := 53, k := 27 }], [], [], [], [{ f := { a := 159, cp := 35, j := 0, c := 35, twoK := 4 }, P := 53, k := 31 }], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 159, cp := 35, j := 2, c := 140, twoK := 8 }, P := 53, k := 43 }], [{ f := { a := 371, cp := 3, j := 0, c := 3, twoK := 4 }, P := 53, k := 44 }], [], [], [], [], [], [], [], [{ f := { a := 159, cp := 5, j := 2, c := 20, twoK := 8 }, P := 53, k := 52 }]] }

set_option maxRecDepth 400000 in
def rec12_15 : FaceRec :=
  { s := 2689,
    a := [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, false, true, true, true, true, true, true, false, false, true, true, true, true, true, true, true, true, true],
    f := [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 159, cp := 1, j := 1, c := 2, twoK := 8 }, P := 53, k := 18 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 53, j := 0, c := 53, twoK := 4 }, P := 53, k := 33 }], [], [{ f := { a := 371, cp := 5, j := 0, c := 5, twoK := 4 }, P := 53, k := 35 }], [], [], [], [], [], [], [{ f := { a := 3, cp := 53, j := 0, c := 53, twoK := 4 }, P := 53, k := 42 }], [{ f := { a := 35, cp := 159, j := 0, c := 159, twoK := 4 }, P := 53, k := 43 }], [], [], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec12_16 : FaceRec :=
  { s := 2809,
    a := [false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true],
    f := [[{ f := { a := 3, cp := 53, j := 0, c := 53, twoK := 4 }, P := 53, k := 0 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 371, cp := 3, j := 0, c := 3, twoK := 4 }, P := 53, k := 17 }], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 159, cp := 1, j := 1, c := 2, twoK := 8 }, P := 53, k := 29 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 53, j := 0, c := 53, twoK := 4 }, P := 53, k := 44 }], [], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec12_17 : FaceRec :=
  { s := 3361,
    a := [true, true, true, true, true, true, true, true, true, true, true, true, false, true, false, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, false, true, true, true, true, true, true, false, true, false, true, true, false, true, true, true, true, true, true, true],
    f := [[], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 159, cp := 5, j := 2, c := 20, twoK := 8 }, P := 53, k := 12 }], [], [{ f := { a := 159, cp := 11, j := 0, c := 11, twoK := 4 }, P := 53, k := 14 }], [], [{ f := { a := 159, cp := 1, j := 1, c := 2, twoK := 8 }, P := 53, k := 16 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 53, j := 0, c := 53, twoK := 4 }, P := 53, k := 31 }], [], [{ f := { a := 159, cp := 5, j := 0, c := 5, twoK := 4 }, P := 53, k := 33 }], [], [], [], [], [], [], [{ f := { a := 3, cp := 53, j := 0, c := 53, twoK := 4 }, P := 53, k := 40 }], [], [{ f := { a := 159, cp := 11, j := 2, c := 44, twoK := 8 }, P := 53, k := 42 }], [], [], [{ f := { a := 159, cp := 55, j := 1, c := 110, twoK := 8 }, P := 53, k := 45 }], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec12_18 : FaceRec :=
  { s := 3481,
    a := [true, true, false, true, true, true, true, true, true, true, true, true, true, true, false, false, true, true, true, true, true, true, true, false, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, false, false, true, true, true, true, true, false, true],
    f := [[], [], [{ f := { a := 159, cp := 35, j := 0, c := 35, twoK := 4 }, P := 53, k := 2 }], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 159, cp := 35, j := 2, c := 140, twoK := 8 }, P := 53, k := 14 }], [{ f := { a := 371, cp := 3, j := 0, c := 3, twoK := 4 }, P := 53, k := 15 }], [], [], [], [], [], [], [], [{ f := { a := 159, cp := 5, j := 2, c := 20, twoK := 8 }, P := 53, k := 23 }], [], [], [], [{ f := { a := 159, cp := 1, j := 1, c := 2, twoK := 8 }, P := 53, k := 27 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 53, j := 0, c := 53, twoK := 4 }, P := 53, k := 42 }], [], [{ f := { a := 159, cp := 5, j := 0, c := 5, twoK := 4 }, P := 53, k := 44 }], [{ f := { a := 55, cp := 53, j := 1, c := 106, twoK := 8 }, P := 53, k := 45 }], [], [], [], [], [], [{ f := { a := 3, cp := 53, j := 0, c := 53, twoK := 4 }, P := 53, k := 51 }], []] }

set_option maxRecDepth 400000 in
def rec12_19 : FaceRec :=
  { s := 3529,
    a := [true, true, true, true, false, true, false, true, true, true, true, true, true, false, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true],
    f := [[], [], [], [], [{ f := { a := 3, cp := 53, j := 0, c := 53, twoK := 4 }, P := 53, k := 4 }], [], [{ f := { a := 371, cp := 5, j := 0, c := 5, twoK := 4 }, P := 53, k := 6 }], [], [], [], [], [], [], [{ f := { a := 3, cp := 53, j := 0, c := 53, twoK := 4 }, P := 53, k := 13 }], [{ f := { a := 35, cp := 159, j := 0, c := 159, twoK := 4 }, P := 53, k := 14 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 159, cp := 1, j := 1, c := 2, twoK := 8 }, P := 53, k := 42 }], [], [], [], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec12_20 : FaceRec :=
  { s := 3721,
    a := [true, true, true, true, true, true, true, true, true, true, true, false, true, false, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, false, true, true, true],
    f := [[], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 53, j := 0, c := 53, twoK := 4 }, P := 53, k := 11 }], [], [{ f := { a := 159, cp := 5, j := 0, c := 5, twoK := 4 }, P := 53, k := 13 }], [], [], [], [], [], [], [{ f := { a := 3, cp := 53, j := 0, c := 53, twoK := 4 }, P := 53, k := 20 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 159, cp := 5, j := 2, c := 20, twoK := 8 }, P := 53, k := 45 }], [], [], [], [{ f := { a := 159, cp := 1, j := 1, c := 2, twoK := 8 }, P := 53, k := 49 }], [], [], []] }

set_option maxRecDepth 400000 in
def rec12_21 : FaceRec :=
  { s := 4321,
    a := [true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, false, true, true, true, true, true, true, false, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, false, false, true, true, true, true, true, true, true, false, true, true, true, false, true],
    f := [[], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 53, j := 0, c := 53, twoK := 4 }, P := 53, k := 13 }], [], [{ f := { a := 159, cp := 5, j := 0, c := 5, twoK := 4 }, P := 53, k := 15 }], [], [], [], [], [], [], [{ f := { a := 3, cp := 53, j := 0, c := 53, twoK := 4 }, P := 53, k := 22 }], [], [], [], [{ f := { a := 159, cp := 35, j := 0, c := 35, twoK := 4 }, P := 53, k := 26 }], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 159, cp := 35, j := 2, c := 140, twoK := 8 }, P := 53, k := 38 }], [{ f := { a := 371, cp := 3, j := 0, c := 3, twoK := 4 }, P := 53, k := 39 }], [], [], [], [], [], [], [], [{ f := { a := 159, cp := 5, j := 2, c := 20, twoK := 8 }, P := 53, k := 47 }], [], [], [], [{ f := { a := 159, cp := 1, j := 1, c := 2, twoK := 8 }, P := 53, k := 51 }], []] }

set_option maxRecDepth 400000 in
def rec12_22 : FaceRec :=
  { s := 4489,
    a := [true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, false, true, true, true, true],
    f := [[], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 371, cp := 3, j := 0, c := 3, twoK := 4 }, P := 53, k := 12 }], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 159, cp := 1, j := 1, c := 2, twoK := 8 }, P := 53, k := 24 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 53, j := 0, c := 53, twoK := 4 }, P := 53, k := 39 }], [], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 53, j := 0, c := 53, twoK := 4 }, P := 53, k := 48 }], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec12_23 : FaceRec :=
  { s := 5041,
    a := [true, true, true, true, true, true, true, false, true, true, false, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, false, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true],
    f := [[], [], [], [], [], [], [], [{ f := { a := 159, cp := 5, j := 2, c := 20, twoK := 8 }, P := 53, k := 7 }], [], [], [{ f := { a := 371, cp := 33, j := 0, c := 33, twoK := 4 }, P := 53, k := 10 }], [{ f := { a := 159, cp := 1, j := 1, c := 2, twoK := 8 }, P := 53, k := 11 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 53, j := 0, c := 53, twoK := 4 }, P := 53, k := 26 }], [], [{ f := { a := 159, cp := 5, j := 0, c := 5, twoK := 4 }, P := 53, k := 28 }], [], [], [], [], [], [], [{ f := { a := 3, cp := 53, j := 0, c := 53, twoK := 4 }, P := 53, k := 35 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec12_24 : FaceRec :=
  { s := 5161,
    a := [true, true, true, true, true, true, true, true, true, false, false, true, true, false, true, true, true, true, false, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, false, true, true, true, true, true, true, false, true, true, true, false, true, true],
    f := [[], [], [], [], [], [], [], [], [], [{ f := { a := 159, cp := 35, j := 2, c := 140, twoK := 8 }, P := 53, k := 9 }], [{ f := { a := 371, cp := 3, j := 0, c := 3, twoK := 4 }, P := 53, k := 10 }], [], [], [{ f := { a := 11, cp := 159, j := 0, c := 159, twoK := 4 }, P := 53, k := 13 }], [], [], [], [], [{ f := { a := 159, cp := 5, j := 2, c := 20, twoK := 8 }, P := 53, k := 18 }], [], [], [], [{ f := { a := 159, cp := 1, j := 1, c := 2, twoK := 8 }, P := 53, k := 22 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 53, j := 0, c := 53, twoK := 4 }, P := 53, k := 37 }], [], [{ f := { a := 159, cp := 5, j := 0, c := 5, twoK := 4 }, P := 53, k := 39 }], [], [], [], [], [], [], [{ f := { a := 3, cp := 53, j := 0, c := 53, twoK := 4 }, P := 53, k := 46 }], [], [], [], [{ f := { a := 159, cp := 35, j := 0, c := 35, twoK := 4 }, P := 53, k := 50 }], [], []] }

set_option maxRecDepth 400000 in
def rec12_25 : FaceRec :=
  { s := 5329,
    a := [true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true],
    f := [[], [], [], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 53, j := 0, c := 53, twoK := 4 }, P := 53, k := 10 }], [], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 53, j := 0, c := 53, twoK := 4 }, P := 53, k := 19 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 371, cp := 3, j := 0, c := 3, twoK := 4 }, P := 53, k := 36 }], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 159, cp := 1, j := 1, c := 2, twoK := 8 }, P := 53, k := 48 }], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec12_26 : FaceRec :=
  { s := 5569,
    a := [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true],
    f := [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 159, cp := 1, j := 1, c := 2, twoK := 8 }, P := 53, k := 17 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 53, j := 0, c := 53, twoK := 4 }, P := 53, k := 32 }], [], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 53, j := 0, c := 53, twoK := 4 }, P := 53, k := 41 }], [], [], [], [], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec12_27 : FaceRec :=
  { s := 6001,
    a := [true, true, true, true, true, true, true, true, false, true, false, true, true, true, true, true, true, false, true, false, true, false, false, true, true, true, true, true, true, true, true, false, true, false, false, true, true, true, true, true, true, true, false, true, false, true, false, false, true, true, true, true, false],
    f := [[], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 53, j := 0, c := 53, twoK := 4 }, P := 53, k := 8 }], [], [{ f := { a := 159, cp := 5, j := 0, c := 5, twoK := 4 }, P := 53, k := 10 }], [], [], [], [], [], [], [{ f := { a := 3, cp := 53, j := 0, c := 53, twoK := 4 }, P := 53, k := 17 }], [], [{ f := { a := 159, cp := 11, j := 2, c := 44, twoK := 8 }, P := 53, k := 19 }], [], [{ f := { a := 159, cp := 35, j := 0, c := 35, twoK := 4 }, P := 53, k := 21 }], [{ f := { a := 159, cp := 55, j := 1, c := 110, twoK := 8 }, P := 53, k := 22 }], [], [], [], [], [], [], [], [], [{ f := { a := 159, cp := 77, j := 2, c := 308, twoK := 8 }, P := 53, k := 31 }], [], [{ f := { a := 159, cp := 35, j := 2, c := 140, twoK := 8 }, P := 53, k := 33 }], [{ f := { a := 371, cp := 3, j := 0, c := 3, twoK := 4 }, P := 53, k := 34 }], [], [], [], [], [], [], [], [{ f := { a := 159, cp := 5, j := 2, c := 20, twoK := 8 }, P := 53, k := 42 }], [], [{ f := { a := 159, cp := 11, j := 0, c := 11, twoK := 4 }, P := 53, k := 44 }], [], [{ f := { a := 159, cp := 1, j := 1, c := 2, twoK := 8 }, P := 53, k := 46 }], [{ f := { a := 159, cp := 77, j := 0, c := 77, twoK := 4 }, P := 53, k := 47 }], [], [], [], [], [{ f := { a := 159, cp := 385, j := 1, c := 770, twoK := 8 }, P := 53, k := 52 }]] }

set_option maxRecDepth 400000 in
def rec12_28 : FaceRec :=
  { s := 6169,
    a := [true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true],
    f := [[], [], [], [], [], [], [], [{ f := { a := 371, cp := 3, j := 0, c := 3, twoK := 4 }, P := 53, k := 7 }], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 159, cp := 1, j := 1, c := 2, twoK := 8 }, P := 53, k := 19 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 53, j := 0, c := 53, twoK := 4 }, P := 53, k := 34 }], [], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 53, j := 0, c := 53, twoK := 4 }, P := 53, k := 43 }], [], [], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec12_29 : FaceRec :=
  { s := 6241,
    a := [true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, false, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, false],
    f := [[], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 159, cp := 5, j := 2, c := 20, twoK := 8 }, P := 53, k := 11 }], [], [], [], [{ f := { a := 159, cp := 1, j := 1, c := 2, twoK := 8 }, P := 53, k := 15 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 53, j := 0, c := 53, twoK := 4 }, P := 53, k := 30 }], [], [{ f := { a := 159, cp := 5, j := 0, c := 5, twoK := 4 }, P := 53, k := 32 }], [], [], [], [], [], [], [{ f := { a := 3, cp := 53, j := 0, c := 53, twoK := 4 }, P := 53, k := 39 }], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 2915, cp := 21, j := 0, c := 21, twoK := 4 }, P := 53, k := 52 }]] }

set_option maxRecDepth 400000 in
def rec12_30 : FaceRec :=
  { s := 6889,
    a := [true, true, true, false, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, false, true, true, false],
    f := [[], [], [], [{ f := { a := 3, cp := 53, j := 0, c := 53, twoK := 4 }, P := 53, k := 3 }], [{ f := { a := 35, cp := 159, j := 0, c := 159, twoK := 4 }, P := 53, k := 4 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 371, cp := 33, j := 0, c := 33, twoK := 4 }, P := 53, k := 31 }], [{ f := { a := 159, cp := 1, j := 1, c := 2, twoK := 8 }, P := 53, k := 32 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 53, j := 0, c := 53, twoK := 4 }, P := 53, k := 47 }], [], [{ f := { a := 371, cp := 5, j := 0, c := 5, twoK := 4 }, P := 53, k := 49 }], [], [], [{ f := { a := 231, cp := 265, j := 1, c := 530, twoK := 8 }, P := 53, k := 52 }]] }

set_option maxRecDepth 400000 in
def rec12_31 : FaceRec :=
  { s := 7561,
    a := [true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, false, true, true, true, true, true],
    f := [[], [{ f := { a := 3, cp := 53, j := 0, c := 53, twoK := 4 }, P := 53, k := 1 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 159, cp := 5, j := 2, c := 20, twoK := 8 }, P := 53, k := 26 }], [], [], [], [{ f := { a := 159, cp := 1, j := 1, c := 2, twoK := 8 }, P := 53, k := 30 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 53, j := 0, c := 53, twoK := 4 }, P := 53, k := 45 }], [], [{ f := { a := 159, cp := 5, j := 0, c := 5, twoK := 4 }, P := 53, k := 47 }], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec12_32 : FaceRec :=
  { s := 7681,
    a := [true, true, true, false, true, false, true, true, true, true, true, true, false, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, false, false, true, true, true, true, true, true, true, false, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true],
    f := [[], [], [], [{ f := { a := 3, cp := 53, j := 0, c := 53, twoK := 4 }, P := 53, k := 3 }], [], [{ f := { a := 159, cp := 5, j := 0, c := 5, twoK := 4 }, P := 53, k := 5 }], [], [], [], [], [], [], [{ f := { a := 3, cp := 53, j := 0, c := 53, twoK := 4 }, P := 53, k := 12 }], [], [], [], [{ f := { a := 159, cp := 35, j := 0, c := 35, twoK := 4 }, P := 53, k := 16 }], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 159, cp := 35, j := 2, c := 140, twoK := 8 }, P := 53, k := 28 }], [{ f := { a := 371, cp := 3, j := 0, c := 3, twoK := 4 }, P := 53, k := 29 }], [], [], [], [], [], [], [], [{ f := { a := 159, cp := 5, j := 2, c := 20, twoK := 8 }, P := 53, k := 37 }], [], [], [], [{ f := { a := 159, cp := 1, j := 1, c := 2, twoK := 8 }, P := 53, k := 41 }], [], [], [], [], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec12_33 : FaceRec :=
  { s := 7921,
    a := [true, true, true, true, true, true, false, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, false, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true],
    f := [[], [], [], [], [], [], [{ f := { a := 159, cp := 5, j := 2, c := 20, twoK := 8 }, P := 53, k := 6 }], [], [], [], [{ f := { a := 159, cp := 1, j := 1, c := 2, twoK := 8 }, P := 53, k := 10 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 53, j := 0, c := 53, twoK := 4 }, P := 53, k := 25 }], [], [{ f := { a := 159, cp := 5, j := 0, c := 5, twoK := 4 }, P := 53, k := 27 }], [], [], [], [], [], [], [{ f := { a := 3, cp := 53, j := 0, c := 53, twoK := 4 }, P := 53, k := 34 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec12_34 : FaceRec :=
  { s := 8089,
    a := [true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true],
    f := [[], [], [], [], [], [], [], [{ f := { a := 3, cp := 53, j := 0, c := 53, twoK := 4 }, P := 53, k := 7 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 159, cp := 1, j := 1, c := 2, twoK := 8 }, P := 53, k := 36 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 53, j := 0, c := 53, twoK := 4 }, P := 53, k := 51 }], []] }

set_option maxRecDepth 400000 in
def rec12_35 : FaceRec :=
  { s := 8761,
    a := [true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, false, false],
    f := [[], [], [], [], [], [{ f := { a := 3, cp := 53, j := 0, c := 53, twoK := 4 }, P := 53, k := 5 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 159, cp := 5, j := 2, c := 20, twoK := 8 }, P := 53, k := 30 }], [], [], [], [{ f := { a := 159, cp := 1, j := 1, c := 2, twoK := 8 }, P := 53, k := 34 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 53, j := 0, c := 53, twoK := 4 }, P := 53, k := 49 }], [], [{ f := { a := 159, cp := 5, j := 0, c := 5, twoK := 4 }, P := 53, k := 51 }], [{ f := { a := 55, cp := 53, j := 1, c := 106, twoK := 8 }, P := 53, k := 52 }]] }

/-- The thirty six records of the prime 53. -/
def data12 : List FaceRec :=
  [rec12_0, rec12_1, rec12_2, rec12_3, rec12_4, rec12_5, rec12_6, rec12_7, rec12_8, rec12_9, rec12_10, rec12_11, rec12_12, rec12_13, rec12_14, rec12_15, rec12_16, rec12_17, rec12_18, rec12_19, rec12_20, rec12_21, rec12_22, rec12_23, rec12_24, rec12_25, rec12_26, rec12_27, rec12_28, rec12_29, rec12_30, rec12_31, rec12_32, rec12_33, rec12_34, rec12_35]

/-- The modulus of stage 12: 9240 * 14107860812636383. -/
def M12 : Nat := 9240 * 14107860812636383

-- Every base class has a record.
set_option maxRecDepth 400000 in
theorem data12_classes : ∀ s ∈ residualClasses, ∃ e ∈ data12, e.s = s := by
  decide

-- Every residue that is not allowed stores a progression with period 53 and
-- offset the residue.
set_option maxRecDepth 400000 in
theorem data12_cells : ∀ e ∈ data12, ∀ t < 53, e.a.getD t false = false →
    ∃ g, g ∈ e.f.getD t ([] : List Nine.Stage4Data.Prog4) ∧ g.P = 53 ∧ g.k = t := by
  decide

-- The facts of every stored face progression.
set_option maxRecDepth 400000 in
theorem data12_facts : ∀ e ∈ data12, ∀ c ∈ e.f, ∀ g ∈ c, FaceFacts 53 e.s g := by
  decide

-- The tables hold 1697 allowed residues and the records store 211
-- face progressions.
set_option maxRecDepth 400000 in
theorem counts12 :
    (data12.flatMap (fun e => e.a)).count true = 1697 ∧
      (data12.flatMap (fun e => e.f.flatMap id)).length = 211 := by
  decide

/-- An integer is undecided after stage 12 when it is undecided after stage
    11 and the residue of its index modulo 53 is allowed. -/
def Residual12 (n : Nat) : Prop :=
  Residual11 n ∧ InFaceTables data12 53 M12 n = true

/-- The cover of stage 12. -/
theorem reduce12 (n : Nat) (hn : 2 ≤ n) (h : ¬ Residual12 n) : Solvable n :=
  face_stage Residual11 reduce11 53 14107860812636383 M12 (by decide) (by decide) (by decide) (by decide)
    data12 data12_classes data12_cells data12_facts n hn h

/-- A least counterexample is undecided after stage 12. -/
theorem least12 (n : Nat) (hn : 2 ≤ n) (h : ¬ Solvable n) (_hmin : ∀ m, 2 ≤ m → m < n → Solvable m) :
    Residual12 n :=
  Classical.byContradiction (fun hc => h (reduce12 n hn hc))

#print axioms data12_classes
#print axioms data12_cells
#print axioms data12_facts
#print axioms counts12
#print axioms reduce12
#print axioms least12

end Nine.Stage12
