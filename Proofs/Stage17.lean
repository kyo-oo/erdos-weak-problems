import Proofs.Stage16

/- Stage 17: the prime 73 by faces (Proofs/Faces.lean).

   The records store 162 face progressions and the tables hold 2466
   allowed residues modulo 73. An integer is undecided after stage 17 when it
   is undecided after stage 16 and the residue of its index modulo 73 is
   allowed for its base class. Every integer at least two that is not undecided
   after stage 17 is solvable, and a least counterexample is undecided after
   stage 17. Every statement is unconditional. -/
namespace Nine.Stage17
open Nine.Fractions Nine.Straus Nine.Cover Nine.Faces Nine.Stage4Data Nine.Stage16

-- The thirty six records of the prime 73.
set_option maxRecDepth 400000 in
def rec17_0 : FaceRec :=
  { s := 1,
    a := [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, false, true, true, false, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true],
    f := [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 15, cp := 73, j := 1, c := 146, twoK := 8 }, P := 73, k := 17 }], [], [], [], [], [], [], [], [{ f := { a := 219, cp := 11, j := 0, c := 11, twoK := 4 }, P := 73, k := 25 }], [], [], [], [], [], [], [], [{ f := { a := 7, cp := 73, j := 2, c := 292, twoK := 8 }, P := 73, k := 33 }], [], [], [{ f := { a := 219, cp := 5, j := 0, c := 5, twoK := 4 }, P := 73, k := 36 }], [], [], [], [], [], [], [], [], [{ f := { a := 7, cp := 73, j := 2, c := 292, twoK := 8 }, P := 73, k := 45 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec17_1 : FaceRec :=
  { s := 169,
    a := [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, false, true, true, false, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true],
    f := [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 11, cp := 219, j := 0, c := 219, twoK := 4 }, P := 73, k := 27 }], [], [{ f := { a := 7, cp := 73, j := 2, c := 292, twoK := 8 }, P := 73, k := 29 }], [], [], [{ f := { a := 511, cp := 5, j := 0, c := 5, twoK := 4 }, P := 73, k := 32 }], [], [], [], [], [], [], [], [], [{ f := { a := 7, cp := 73, j := 2, c := 292, twoK := 8 }, P := 73, k := 41 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec17_2 : FaceRec :=
  { s := 289,
    a := [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, false, true, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true],
    f := [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 11, cp := 365, j := 0, c := 365, twoK := 4 }, P := 73, k := 45 }], [], [{ f := { a := 7, cp := 73, j := 0, c := 73, twoK := 4 }, P := 73, k := 47 }], [], [], [], [], [], [{ f := { a := 511, cp := 5, j := 1, c := 10, twoK := 8 }, P := 73, k := 53 }], [], [], [], [], [], [{ f := { a := 7, cp := 73, j := 0, c := 73, twoK := 4 }, P := 73, k := 59 }], [], [], [], [], [], [], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec17_3 : FaceRec :=
  { s := 361,
    a := [true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, false, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true],
    f := [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 7, cp := 73, j := 1, c := 146, twoK := 8 }, P := 73, k := 14 }], [], [], [{ f := { a := 219, cp := 5, j := 0, c := 5, twoK := 4 }, P := 73, k := 17 }], [], [], [], [], [], [], [], [], [{ f := { a := 7, cp := 73, j := 1, c := 146, twoK := 8 }, P := 73, k := 26 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 15, cp := 73, j := 1, c := 146, twoK := 8 }, P := 73, k := 71 }], []] }

set_option maxRecDepth 400000 in
def rec17_4 : FaceRec :=
  { s := 529,
    a := [true, true, false, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true],
    f := [[], [], [{ f := { a := 219, cp := 11, j := 0, c := 11, twoK := 4 }, P := 73, k := 2 }], [], [], [], [], [], [], [], [{ f := { a := 7, cp := 73, j := 1, c := 146, twoK := 8 }, P := 73, k := 10 }], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 7, cp := 73, j := 1, c := 146, twoK := 8 }, P := 73, k := 22 }], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 1095, cp := 7, j := 1, c := 14, twoK := 8 }, P := 73, k := 33 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec17_5 : FaceRec :=
  { s := 841,
    a := [true, true, true, true, true, false, true, true, true, true, true, false, true, false, true, true, false, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true],
    f := [[], [], [], [], [], [{ f := { a := 1095, cp := 11, j := 0, c := 11, twoK := 4 }, P := 73, k := 5 }], [], [], [], [], [], [{ f := { a := 11, cp := 73, j := 0, c := 73, twoK := 4 }, P := 73, k := 11 }], [], [{ f := { a := 7, cp := 73, j := 2, c := 292, twoK := 8 }, P := 73, k := 13 }], [], [], [{ f := { a := 219, cp := 5, j := 0, c := 5, twoK := 4 }, P := 73, k := 16 }], [], [], [], [], [], [], [], [], [{ f := { a := 7, cp := 73, j := 2, c := 292, twoK := 8 }, P := 73, k := 25 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 15, cp := 73, j := 1, c := 146, twoK := 8 }, P := 73, k := 70 }], [], []] }

set_option maxRecDepth 400000 in
def rec17_6 : FaceRec :=
  { s := 961,
    a := [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, false, true, true, false, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true],
    f := [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 15, cp := 73, j := 1, c := 146, twoK := 8 }, P := 73, k := 15 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 11, cp := 219, j := 0, c := 219, twoK := 4 }, P := 73, k := 29 }], [], [{ f := { a := 7, cp := 73, j := 0, c := 73, twoK := 4 }, P := 73, k := 31 }], [], [], [{ f := { a := 219, cp := 5, j := 0, c := 5, twoK := 4 }, P := 73, k := 34 }], [], [], [], [], [], [], [], [], [{ f := { a := 7, cp := 73, j := 0, c := 73, twoK := 4 }, P := 73, k := 43 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec17_7 : FaceRec :=
  { s := 1201,
    a := [true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, false, true, true],
    f := [[], [], [], [], [], [], [{ f := { a := 7, cp := 73, j := 1, c := 146, twoK := 8 }, P := 73, k := 6 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 15, cp := 73, j := 1, c := 146, twoK := 8 }, P := 73, k := 51 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 7, cp := 73, j := 1, c := 146, twoK := 8 }, P := 73, k := 67 }], [], [], [{ f := { a := 219, cp := 5, j := 0, c := 5, twoK := 4 }, P := 73, k := 70 }], [], []] }

set_option maxRecDepth 400000 in
def rec17_8 : FaceRec :=
  { s := 1369,
    a := [true, true, false, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, false, true, true, true, true, true, true, true, true, true],
    f := [[], [], [{ f := { a := 7, cp := 73, j := 1, c := 146, twoK := 8 }, P := 73, k := 2 }], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 1095, cp := 7, j := 1, c := 14, twoK := 8 }, P := 73, k := 13 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 1095, cp := 11, j := 2, c := 44, twoK := 8 }, P := 73, k := 31 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 11, cp := 73, j := 0, c := 73, twoK := 4 }, P := 73, k := 61 }], [], [{ f := { a := 7, cp := 73, j := 1, c := 146, twoK := 8 }, P := 73, k := 63 }], [], [], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec17_9 : FaceRec :=
  { s := 1681,
    a := [true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, false, true, true, true],
    f := [[], [], [], [], [], [{ f := { a := 7, cp := 73, j := 2, c := 292, twoK := 8 }, P := 73, k := 5 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 15, cp := 73, j := 1, c := 146, twoK := 8 }, P := 73, k := 50 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 7, cp := 73, j := 2, c := 292, twoK := 8 }, P := 73, k := 66 }], [], [], [{ f := { a := 219, cp := 5, j := 0, c := 5, twoK := 4 }, P := 73, k := 69 }], [], [], []] }

set_option maxRecDepth 400000 in
def rec17_10 : FaceRec :=
  { s := 1849,
    a := [true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, false, true, true, false, true, true, true, true, true, true, true],
    f := [[], [{ f := { a := 7, cp := 73, j := 2, c := 292, twoK := 8 }, P := 73, k := 1 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 219, cp := 11, j := 0, c := 11, twoK := 4 }, P := 73, k := 54 }], [], [], [], [], [], [], [], [{ f := { a := 7, cp := 73, j := 2, c := 292, twoK := 8 }, P := 73, k := 62 }], [], [], [{ f := { a := 511, cp := 5, j := 0, c := 5, twoK := 4 }, P := 73, k := 65 }], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec17_11 : FaceRec :=
  { s := 2041,
    a := [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, false, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true],
    f := [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 15, cp := 73, j := 1, c := 146, twoK := 8 }, P := 73, k := 31 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 7, cp := 73, j := 1, c := 146, twoK := 8 }, P := 73, k := 47 }], [], [], [{ f := { a := 219, cp := 5, j := 0, c := 5, twoK := 4 }, P := 73, k := 50 }], [], [], [], [], [], [], [], [], [{ f := { a := 7, cp := 73, j := 1, c := 146, twoK := 8 }, P := 73, k := 59 }], [], [], [], [], [], [], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec17_12 : FaceRec :=
  { s := 2209,
    a := [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, false, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true],
    f := [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 11, cp := 1095, j := 0, c := 1095, twoK := 4 }, P := 73, k := 41 }], [], [{ f := { a := 7, cp := 73, j := 1, c := 146, twoK := 8 }, P := 73, k := 43 }], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 7, cp := 73, j := 1, c := 146, twoK := 8 }, P := 73, k := 55 }], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 1095, cp := 7, j := 1, c := 14, twoK := 8 }, P := 73, k := 66 }], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec17_13 : FaceRec :=
  { s := 2521,
    a := [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, false, true, true, false, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true],
    f := [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 15, cp := 73, j := 1, c := 146, twoK := 8 }, P := 73, k := 30 }], [], [], [], [], [], [{ f := { a := 55, cp := 511, j := 0, c := 511, twoK := 4 }, P := 73, k := 36 }], [], [], [], [], [], [], [], [], [], [{ f := { a := 7, cp := 73, j := 2, c := 292, twoK := 8 }, P := 73, k := 46 }], [], [], [{ f := { a := 219, cp := 5, j := 0, c := 5, twoK := 4 }, P := 73, k := 49 }], [], [], [], [], [], [], [], [], [{ f := { a := 7, cp := 73, j := 2, c := 292, twoK := 8 }, P := 73, k := 58 }], [], [], [], [], [], [], [], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec17_14 : FaceRec :=
  { s := 2641,
    a := [true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, false, true, true, false, true, true, true, true, true],
    f := [[], [], [], [{ f := { a := 7, cp := 73, j := 0, c := 73, twoK := 4 }, P := 73, k := 3 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 15, cp := 73, j := 1, c := 146, twoK := 8 }, P := 73, k := 48 }], [], [], [], [], [], [], [], [{ f := { a := 219, cp := 11, j := 0, c := 11, twoK := 4 }, P := 73, k := 56 }], [], [], [], [], [], [], [], [{ f := { a := 7, cp := 73, j := 0, c := 73, twoK := 4 }, P := 73, k := 64 }], [], [], [{ f := { a := 219, cp := 5, j := 0, c := 5, twoK := 4 }, P := 73, k := 67 }], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec17_15 : FaceRec :=
  { s := 2689,
    a := [true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, false, true, true, false, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true],
    f := [[], [], [], [], [], [], [], [], [], [], [{ f := { a := 1095, cp := 11, j := 2, c := 44, twoK := 8 }, P := 73, k := 10 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 11, cp := 73, j := 0, c := 73, twoK := 4 }, P := 73, k := 40 }], [], [{ f := { a := 7, cp := 73, j := 2, c := 292, twoK := 8 }, P := 73, k := 42 }], [], [], [{ f := { a := 511, cp := 5, j := 0, c := 5, twoK := 4 }, P := 73, k := 45 }], [], [], [], [], [], [], [], [], [{ f := { a := 7, cp := 73, j := 2, c := 292, twoK := 8 }, P := 73, k := 54 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec17_16 : FaceRec :=
  { s := 2809,
    a := [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, false, true, true, true, true, true, false, true, true, true, true, true, false],
    f := [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 11, cp := 219, j := 0, c := 219, twoK := 4 }, P := 73, k := 58 }], [], [{ f := { a := 7, cp := 73, j := 0, c := 73, twoK := 4 }, P := 73, k := 60 }], [], [], [], [], [], [{ f := { a := 511, cp := 5, j := 1, c := 10, twoK := 8 }, P := 73, k := 66 }], [], [], [], [], [], [{ f := { a := 7, cp := 73, j := 0, c := 73, twoK := 4 }, P := 73, k := 72 }]] }

set_option maxRecDepth 400000 in
def rec17_17 : FaceRec :=
  { s := 3361,
    a := [true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, false, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true],
    f := [[], [], [], [], [], [], [], [], [], [], [{ f := { a := 15, cp := 73, j := 1, c := 146, twoK := 8 }, P := 73, k := 10 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 7, cp := 73, j := 2, c := 292, twoK := 8 }, P := 73, k := 26 }], [], [], [{ f := { a := 219, cp := 5, j := 0, c := 5, twoK := 4 }, P := 73, k := 29 }], [], [], [], [], [], [], [], [], [{ f := { a := 7, cp := 73, j := 2, c := 292, twoK := 8 }, P := 73, k := 38 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec17_18 : FaceRec :=
  { s := 3481,
    a := [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, false, true, true, true, true, true, false, true, false, true, true, false, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true],
    f := [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 803, cp := 7, j := 0, c := 7, twoK := 4 }, P := 73, k := 19 }], [], [], [], [], [], [], [], [], [{ f := { a := 15, cp := 73, j := 1, c := 146, twoK := 8 }, P := 73, k := 28 }], [], [], [], [], [], [], [], [{ f := { a := 1095, cp := 11, j := 0, c := 11, twoK := 4 }, P := 73, k := 36 }], [], [], [], [], [], [{ f := { a := 11, cp := 73, j := 0, c := 73, twoK := 4 }, P := 73, k := 42 }], [], [{ f := { a := 7, cp := 73, j := 0, c := 73, twoK := 4 }, P := 73, k := 44 }], [], [], [{ f := { a := 219, cp := 5, j := 0, c := 5, twoK := 4 }, P := 73, k := 47 }], [], [], [], [], [], [], [], [], [{ f := { a := 7, cp := 73, j := 0, c := 73, twoK := 4 }, P := 73, k := 56 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec17_19 : FaceRec :=
  { s := 3529,
    a := [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, false, true, true, false, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true],
    f := [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 11, cp := 1095, j := 0, c := 1095, twoK := 4 }, P := 73, k := 20 }], [], [{ f := { a := 7, cp := 73, j := 2, c := 292, twoK := 8 }, P := 73, k := 22 }], [], [], [{ f := { a := 511, cp := 5, j := 0, c := 5, twoK := 4 }, P := 73, k := 25 }], [], [], [], [], [], [], [], [], [{ f := { a := 7, cp := 73, j := 2, c := 292, twoK := 8 }, P := 73, k := 34 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec17_20 : FaceRec :=
  { s := 3721,
    a := [true, true, true, true, true, true, true, false, true, true, false, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true],
    f := [[], [], [], [], [], [], [], [{ f := { a := 7, cp := 73, j := 1, c := 146, twoK := 8 }, P := 73, k := 7 }], [], [], [{ f := { a := 219, cp := 5, j := 0, c := 5, twoK := 4 }, P := 73, k := 10 }], [], [], [], [], [], [], [], [], [{ f := { a := 7, cp := 73, j := 1, c := 146, twoK := 8 }, P := 73, k := 19 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 15, cp := 73, j := 1, c := 146, twoK := 8 }, P := 73, k := 64 }], [], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec17_21 : FaceRec :=
  { s := 4321,
    a := [true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, false, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true],
    f := [[], [], [], [], [], [], [], [], [{ f := { a := 15, cp := 73, j := 1, c := 146, twoK := 8 }, P := 73, k := 8 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 7, cp := 73, j := 0, c := 73, twoK := 4 }, P := 73, k := 24 }], [], [], [{ f := { a := 219, cp := 5, j := 0, c := 5, twoK := 4 }, P := 73, k := 27 }], [], [], [], [], [], [], [], [], [{ f := { a := 7, cp := 73, j := 0, c := 73, twoK := 4 }, P := 73, k := 36 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec17_22 : FaceRec :=
  { s := 4489,
    a := [true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true],
    f := [[], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 219, cp := 11, j := 0, c := 11, twoK := 4 }, P := 73, k := 12 }], [], [], [], [], [], [], [], [{ f := { a := 7, cp := 73, j := 0, c := 73, twoK := 4 }, P := 73, k := 20 }], [], [], [], [], [], [{ f := { a := 511, cp := 5, j := 1, c := 10, twoK := 8 }, P := 73, k := 26 }], [], [], [], [], [], [{ f := { a := 7, cp := 73, j := 0, c := 73, twoK := 4 }, P := 73, k := 32 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec17_23 : FaceRec :=
  { s := 5041,
    a := [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, false, true, true, true, true, true, true, true, true, false, true],
    f := [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 15, cp := 73, j := 1, c := 146, twoK := 8 }, P := 73, k := 43 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 7, cp := 73, j := 2, c := 292, twoK := 8 }, P := 73, k := 59 }], [], [], [{ f := { a := 219, cp := 5, j := 0, c := 5, twoK := 4 }, P := 73, k := 62 }], [], [], [], [], [], [], [], [], [{ f := { a := 7, cp := 73, j := 2, c := 292, twoK := 8 }, P := 73, k := 71 }], []] }

set_option maxRecDepth 400000 in
def rec17_24 : FaceRec :=
  { s := 5161,
    a := [true, true, true, true, false, true, true, false, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true],
    f := [[], [], [], [], [{ f := { a := 7, cp := 73, j := 0, c := 73, twoK := 4 }, P := 73, k := 4 }], [], [], [{ f := { a := 219, cp := 5, j := 0, c := 5, twoK := 4 }, P := 73, k := 7 }], [], [], [], [], [], [], [], [], [{ f := { a := 7, cp := 73, j := 0, c := 73, twoK := 4 }, P := 73, k := 16 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 15, cp := 73, j := 1, c := 146, twoK := 8 }, P := 73, k := 61 }], [], [], [], [], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec17_25 : FaceRec :=
  { s := 5329,
    a := [false, true, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true],
    f := [[{ f := { a := 7, cp := 73, j := 0, c := 73, twoK := 4 }, P := 73, k := 0 }], [], [], [], [], [], [{ f := { a := 511, cp := 5, j := 1, c := 10, twoK := 8 }, P := 73, k := 6 }], [], [], [], [], [], [{ f := { a := 7, cp := 73, j := 0, c := 73, twoK := 4 }, P := 73, k := 12 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 1095, cp := 11, j := 2, c := 44, twoK := 8 }, P := 73, k := 41 }], [], [], [], [], [], [], [{ f := { a := 803, cp := 7, j := 0, c := 7, twoK := 4 }, P := 73, k := 48 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 11, cp := 73, j := 0, c := 73, twoK := 4 }, P := 73, k := 71 }], []] }

set_option maxRecDepth 400000 in
def rec17_26 : FaceRec :=
  { s := 5569,
    a := [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, false, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true],
    f := [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 11, cp := 365, j := 0, c := 365, twoK := 4 }, P := 73, k := 34 }], [], [{ f := { a := 7, cp := 73, j := 1, c := 146, twoK := 8 }, P := 73, k := 36 }], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 7, cp := 73, j := 1, c := 146, twoK := 8 }, P := 73, k := 48 }], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 1095, cp := 7, j := 1, c := 14, twoK := 8 }, P := 73, k := 59 }], [], [], [], [], [], [], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec17_27 : FaceRec :=
  { s := 6001,
    a := [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, false, true, true, true, true, true, true, true, true, false, true, true, true],
    f := [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 15, cp := 73, j := 1, c := 146, twoK := 8 }, P := 73, k := 41 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 7, cp := 73, j := 0, c := 73, twoK := 4 }, P := 73, k := 57 }], [], [], [{ f := { a := 219, cp := 5, j := 0, c := 5, twoK := 4 }, P := 73, k := 60 }], [], [], [], [], [], [], [], [], [{ f := { a := 7, cp := 73, j := 0, c := 73, twoK := 4 }, P := 73, k := 69 }], [], [], []] }

set_option maxRecDepth 400000 in
def rec17_28 : FaceRec :=
  { s := 6169,
    a := [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, false, true, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, true, true],
    f := [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 11, cp := 1095, j := 0, c := 1095, twoK := 4 }, P := 73, k := 51 }], [], [{ f := { a := 7, cp := 73, j := 0, c := 73, twoK := 4 }, P := 73, k := 53 }], [], [], [], [], [], [{ f := { a := 511, cp := 5, j := 1, c := 10, twoK := 8 }, P := 73, k := 59 }], [], [], [], [], [], [{ f := { a := 7, cp := 73, j := 0, c := 73, twoK := 4 }, P := 73, k := 65 }], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec17_29 : FaceRec :=
  { s := 6241,
    a := [true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, false, true, true, false, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true],
    f := [[], [], [], [], [{ f := { a := 15, cp := 73, j := 1, c := 146, twoK := 8 }, P := 73, k := 4 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 11, cp := 219, j := 0, c := 219, twoK := 4 }, P := 73, k := 18 }], [], [{ f := { a := 7, cp := 73, j := 1, c := 146, twoK := 8 }, P := 73, k := 20 }], [], [], [{ f := { a := 219, cp := 5, j := 0, c := 5, twoK := 4 }, P := 73, k := 23 }], [], [], [], [], [], [], [], [], [{ f := { a := 7, cp := 73, j := 1, c := 146, twoK := 8 }, P := 73, k := 32 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec17_30 : FaceRec :=
  { s := 6889,
    a := [true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, false, true, true, false, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true],
    f := [[], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 11, cp := 365, j := 0, c := 365, twoK := 4 }, P := 73, k := 13 }], [], [{ f := { a := 7, cp := 73, j := 2, c := 292, twoK := 8 }, P := 73, k := 15 }], [], [], [{ f := { a := 511, cp := 5, j := 0, c := 5, twoK := 4 }, P := 73, k := 18 }], [], [], [], [], [], [], [], [], [{ f := { a := 7, cp := 73, j := 2, c := 292, twoK := 8 }, P := 73, k := 27 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec17_31 : FaceRec :=
  { s := 7561,
    a := [true, true, false, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, false],
    f := [[], [], [{ f := { a := 219, cp := 5, j := 0, c := 5, twoK := 4 }, P := 73, k := 2 }], [], [], [], [], [], [], [], [], [{ f := { a := 7, cp := 73, j := 2, c := 292, twoK := 8 }, P := 73, k := 11 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 15, cp := 73, j := 1, c := 146, twoK := 8 }, P := 73, k := 56 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 11, cp := 219, j := 0, c := 219, twoK := 4 }, P := 73, k := 70 }], [], [{ f := { a := 7, cp := 73, j := 2, c := 292, twoK := 8 }, P := 73, k := 72 }]] }

set_option maxRecDepth 400000 in
def rec17_32 : FaceRec :=
  { s := 7681,
    a := [true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, false, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true],
    f := [[], [{ f := { a := 15, cp := 73, j := 1, c := 146, twoK := 8 }, P := 73, k := 1 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 7, cp := 73, j := 0, c := 73, twoK := 4 }, P := 73, k := 17 }], [], [], [{ f := { a := 219, cp := 5, j := 0, c := 5, twoK := 4 }, P := 73, k := 20 }], [], [], [], [], [], [], [], [], [{ f := { a := 7, cp := 73, j := 0, c := 73, twoK := 4 }, P := 73, k := 29 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec17_33 : FaceRec :=
  { s := 7921,
    a := [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, false, true, true, false, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true],
    f := [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 15, cp := 73, j := 1, c := 146, twoK := 8 }, P := 73, k := 37 }], [], [], [], [], [], [], [], [{ f := { a := 219, cp := 11, j := 0, c := 11, twoK := 4 }, P := 73, k := 45 }], [], [], [], [], [], [], [], [{ f := { a := 7, cp := 73, j := 1, c := 146, twoK := 8 }, P := 73, k := 53 }], [], [], [{ f := { a := 219, cp := 5, j := 0, c := 5, twoK := 4 }, P := 73, k := 56 }], [], [], [], [], [], [], [], [], [{ f := { a := 7, cp := 73, j := 1, c := 146, twoK := 8 }, P := 73, k := 65 }], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec17_34 : FaceRec :=
  { s := 8089,
    a := [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, false, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, false],
    f := [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 11, cp := 219, j := 0, c := 219, twoK := 4 }, P := 73, k := 47 }], [], [{ f := { a := 7, cp := 73, j := 1, c := 146, twoK := 8 }, P := 73, k := 49 }], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 7, cp := 73, j := 1, c := 146, twoK := 8 }, P := 73, k := 61 }], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 1095, cp := 7, j := 1, c := 14, twoK := 8 }, P := 73, k := 72 }]] }

set_option maxRecDepth 400000 in
def rec17_35 : FaceRec :=
  { s := 8761,
    a := [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, false, true, true, true, true, true, false, true, false, true, true, false, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true],
    f := [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 15, cp := 73, j := 1, c := 146, twoK := 8 }, P := 73, k := 17 }], [], [], [], [], [], [], [], [{ f := { a := 1095, cp := 11, j := 0, c := 11, twoK := 4 }, P := 73, k := 25 }], [], [], [], [], [], [{ f := { a := 11, cp := 73, j := 0, c := 73, twoK := 4 }, P := 73, k := 31 }], [], [{ f := { a := 7, cp := 73, j := 1, c := 146, twoK := 8 }, P := 73, k := 33 }], [], [], [{ f := { a := 219, cp := 5, j := 0, c := 5, twoK := 4 }, P := 73, k := 36 }], [], [], [], [], [], [], [], [], [{ f := { a := 7, cp := 73, j := 1, c := 146, twoK := 8 }, P := 73, k := 45 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []] }

/-- The thirty six records of the prime 73. -/
def data17 : List FaceRec :=
  [rec17_0, rec17_1, rec17_2, rec17_3, rec17_4, rec17_5, rec17_6, rec17_7, rec17_8, rec17_9, rec17_10, rec17_11, rec17_12, rec17_13, rec17_14, rec17_15, rec17_16, rec17_17, rec17_18, rec17_19, rec17_20, rec17_21, rec17_22, rec17_23, rec17_24, rec17_25, rec17_26, rec17_27, rec17_28, rec17_29, rec17_30, rec17_31, rec17_32, rec17_33, rec17_34, rec17_35]

/-- The modulus of stage 17: 9240 * 17631896363311265866069837. -/
def M17 : Nat := 9240 * 17631896363311265866069837

-- Every base class has a record.
set_option maxRecDepth 400000 in
theorem data17_classes : ∀ s ∈ residualClasses, ∃ e ∈ data17, e.s = s := by
  decide

-- Every residue that is not allowed stores a progression with period 73 and
-- offset the residue.
set_option maxRecDepth 400000 in
theorem data17_cells : ∀ e ∈ data17, ∀ t < 73, e.a.getD t false = false →
    ∃ g, g ∈ e.f.getD t ([] : List Nine.Stage4Data.Prog4) ∧ g.P = 73 ∧ g.k = t := by
  decide

-- The facts of every stored face progression.
set_option maxRecDepth 400000 in
theorem data17_facts : ∀ e ∈ data17, ∀ c ∈ e.f, ∀ g ∈ c, FaceFacts 73 e.s g := by
  decide

-- The tables hold 2466 allowed residues and the records store 162
-- face progressions.
set_option maxRecDepth 400000 in
theorem counts17 :
    (data17.flatMap (fun e => e.a)).count true = 2466 ∧
      (data17.flatMap (fun e => e.f.flatMap id)).length = 162 := by
  decide

/-- An integer is undecided after stage 17 when it is undecided after stage
    16 and the residue of its index modulo 73 is allowed. -/
def Residual17 (n : Nat) : Prop :=
  Residual16 n ∧ InFaceTables data17 73 M17 n = true

/-- The cover of stage 17. -/
theorem reduce17 (n : Nat) (hn : 2 ≤ n) (h : ¬ Residual17 n) : Solvable n :=
  face_stage Residual16 reduce16 73 17631896363311265866069837 M17 (by decide) (by decide) (by decide) (by decide)
    data17 data17_classes data17_cells data17_facts n hn h

/-- A least counterexample is undecided after stage 17. -/
theorem least17 (n : Nat) (hn : 2 ≤ n) (h : ¬ Solvable n) (_hmin : ∀ m, 2 ≤ m → m < n → Solvable m) :
    Residual17 n :=
  Classical.byContradiction (fun hc => h (reduce17 n hn hc))

#print axioms data17_classes
#print axioms data17_cells
#print axioms data17_facts
#print axioms counts17
#print axioms reduce17
#print axioms least17

end Nine.Stage17
