import Proofs.Stage17

/- Stage 18: the prime 79 by faces (Proofs/Faces.lean).

   The records store 268 face progressions and the tables hold 2576
   allowed residues modulo 79. An integer is undecided after stage 18 when it
   is undecided after stage 17 and the residue of its index modulo 79 is
   allowed for its base class. Every integer at least two that is not undecided
   after stage 18 is solvable, and a least counterexample is undecided after
   stage 18. Every statement is unconditional. -/
namespace Nine.Stage18
open Nine.Fractions Nine.Straus Nine.Cover Nine.Faces Nine.Stage4Data Nine.Stage17

-- The thirty six records of the prime 79.
set_option maxRecDepth 400000 in
def rec18_0 : FaceRec :=
  { s := 1,
    a := [true, true, true, false, true, true, true, false, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, false, false, true, true, true, false, true, true, true, true, true, true, true, false, true, true, true, true, false, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true],
    f := [[], [], [], [{ f := { a := 79, cp := 1, j := 1, c := 2, twoK := 8 }, P := 79, k := 3 }], [], [], [], [{ f := { a := 79, cp := 5, j := 0, c := 5, twoK := 4 }, P := 79, k := 7 }], [], [], [], [], [], [], [], [{ f := { a := 395, cp := 11, j := 0, c := 11, twoK := 4 }, P := 79, k := 15 }], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 79, cp := 5, j := 2, c := 20, twoK := 8 }, P := 79, k := 27 }], [{ f := { a := 79, cp := 1, j := 0, c := 1, twoK := 4 }, P := 79, k := 28 }], [], [], [], [{ f := { a := 79, cp := 1, j := 2, c := 4, twoK := 8 }, P := 79, k := 32 }], [], [], [], [], [], [], [], [{ f := { a := 79, cp := 5, j := 1, c := 10, twoK := 8 }, P := 79, k := 40 }], [], [], [], [], [{ f := { a := 55, cp := 79, j := 2, c := 316, twoK := 8 }, P := 79, k := 45 }], [], [], [], [], [], [], [], [{ f := { a := 55, cp := 79, j := 2, c := 316, twoK := 8 }, P := 79, k := 53 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec18_1 : FaceRec :=
  { s := 169,
    a := [true, true, true, true, true, false, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true],
    f := [[], [], [], [], [], [{ f := { a := 79, cp := 1, j := 0, c := 1, twoK := 4 }, P := 79, k := 5 }], [], [], [], [{ f := { a := 79, cp := 1, j := 2, c := 4, twoK := 8 }, P := 79, k := 9 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 11, cp := 395, j := 0, c := 395, twoK := 4 }, P := 79, k := 30 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 79, cp := 1, j := 1, c := 2, twoK := 8 }, P := 79, k := 59 }], [{ f := { a := 11, cp := 395, j := 0, c := 395, twoK := 4 }, P := 79, k := 60 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec18_2 : FaceRec :=
  { s := 289,
    a := [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true],
    f := [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 79, cp := 1, j := 1, c := 2, twoK := 8 }, P := 79, k := 20 }], [{ f := { a := 11, cp := 79, j := 0, c := 79, twoK := 4 }, P := 79, k := 21 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 79, cp := 1, j := 0, c := 1, twoK := 4 }, P := 79, k := 45 }], [], [], [], [{ f := { a := 79, cp := 1, j := 2, c := 4, twoK := 8 }, P := 79, k := 49 }], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 55, cp := 79, j := 0, c := 79, twoK := 4 }, P := 79, k := 62 }], [], [], [], [], [], [], [], [{ f := { a := 11, cp := 79, j := 0, c := 79, twoK := 4 }, P := 79, k := 70 }], [], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec18_3 : FaceRec :=
  { s := 361,
    a := [true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, false, true, true, false, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, false, false, false, true, true, false, true, true, true, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, false, false, true, true, true, false, true, true, true, true, true],
    f := [[], [], [{ f := { a := 79, cp := 5, j := 1, c := 10, twoK := 8 }, P := 79, k := 2 }], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 11, cp := 237, j := 0, c := 237, twoK := 4 }, P := 79, k := 15 }], [], [], [{ f := { a := 79, cp := 11, j := 1, c := 22, twoK := 8 }, P := 79, k := 18 }], [], [], [{ f := { a := 79, cp := 11, j := 2, c := 44, twoK := 8 }, P := 79, k := 21 }], [], [], [], [], [], [], [], [], [{ f := { a := 79, cp := 55, j := 1, c := 110, twoK := 8 }, P := 79, k := 30 }], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 395, cp := 21, j := 0, c := 21, twoK := 4 }, P := 79, k := 43 }], [{ f := { a := 79, cp := 1, j := 1, c := 2, twoK := 8 }, P := 79, k := 44 }], [{ f := { a := 11, cp := 237, j := 0, c := 237, twoK := 4 }, P := 79, k := 45 }], [], [], [{ f := { a := 79, cp := 5, j := 0, c := 5, twoK := 4 }, P := 79, k := 48 }], [], [], [], [], [], [], [], [{ f := { a := 79, cp := 11, j := 0, c := 11, twoK := 4 }, P := 79, k := 56 }], [], [], [], [], [], [{ f := { a := 79, cp := 55, j := 0, c := 55, twoK := 4 }, P := 79, k := 62 }], [], [], [], [], [], [{ f := { a := 79, cp := 5, j := 2, c := 20, twoK := 8 }, P := 79, k := 68 }], [{ f := { a := 79, cp := 1, j := 0, c := 1, twoK := 4 }, P := 79, k := 69 }], [], [], [], [{ f := { a := 79, cp := 1, j := 2, c := 4, twoK := 8 }, P := 79, k := 73 }], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec18_4 : FaceRec :=
  { s := 529,
    a := [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true],
    f := [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 79, cp := 1, j := 1, c := 2, twoK := 8 }, P := 79, k := 21 }], [{ f := { a := 11, cp := 1185, j := 0, c := 1185, twoK := 4 }, P := 79, k := 22 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 79, cp := 1, j := 0, c := 1, twoK := 4 }, P := 79, k := 46 }], [], [], [], [{ f := { a := 79, cp := 1, j := 2, c := 4, twoK := 8 }, P := 79, k := 50 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 11, cp := 1185, j := 0, c := 1185, twoK := 4 }, P := 79, k := 71 }], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec18_5 : FaceRec :=
  { s := 841,
    a := [true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, false, true, true, true, false, true, true, true],
    f := [[], [], [], [], [{ f := { a := 79, cp := 5, j := 1, c := 10, twoK := 8 }, P := 79, k := 4 }], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 79, cp := 79, j := 0, c := 79, twoK := 4 }, P := 79, k := 17 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 79, cp := 1, j := 1, c := 2, twoK := 8 }, P := 79, k := 46 }], [], [], [], [{ f := { a := 79, cp := 5, j := 0, c := 5, twoK := 4 }, P := 79, k := 50 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 79, cp := 5, j := 2, c := 20, twoK := 8 }, P := 79, k := 70 }], [{ f := { a := 79, cp := 1, j := 0, c := 1, twoK := 4 }, P := 79, k := 71 }], [], [], [], [{ f := { a := 79, cp := 1, j := 2, c := 4, twoK := 8 }, P := 79, k := 75 }], [], [], []] }

set_option maxRecDepth 400000 in
def rec18_6 : FaceRec :=
  { s := 961,
    a := [true, true, true, true, true, true, true, false, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, false, true, true, true, false, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true],
    f := [[], [], [], [], [], [], [], [{ f := { a := 79, cp := 1, j := 1, c := 2, twoK := 8 }, P := 79, k := 7 }], [], [], [], [{ f := { a := 79, cp := 5, j := 0, c := 5, twoK := 4 }, P := 79, k := 11 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 79, cp := 5, j := 2, c := 20, twoK := 8 }, P := 79, k := 31 }], [{ f := { a := 79, cp := 1, j := 0, c := 1, twoK := 4 }, P := 79, k := 32 }], [], [], [], [{ f := { a := 79, cp := 1, j := 2, c := 4, twoK := 8 }, P := 79, k := 36 }], [], [], [], [], [], [], [], [{ f := { a := 79, cp := 5, j := 1, c := 10, twoK := 8 }, P := 79, k := 44 }], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 79, cp := 79, j := 0, c := 79, twoK := 4 }, P := 79, k := 57 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec18_7 : FaceRec :=
  { s := 1201,
    a := [true, true, true, true, true, true, true, false, false, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, false, true, true, true, false, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true],
    f := [[], [], [], [], [], [], [], [{ f := { a := 395, cp := 21, j := 0, c := 21, twoK := 4 }, P := 79, k := 7 }], [{ f := { a := 79, cp := 1, j := 1, c := 2, twoK := 8 }, P := 79, k := 8 }], [], [], [], [{ f := { a := 79, cp := 5, j := 0, c := 5, twoK := 4 }, P := 79, k := 12 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 79, cp := 5, j := 2, c := 20, twoK := 8 }, P := 79, k := 32 }], [{ f := { a := 79, cp := 1, j := 0, c := 1, twoK := 4 }, P := 79, k := 33 }], [], [], [], [{ f := { a := 79, cp := 1, j := 2, c := 4, twoK := 8 }, P := 79, k := 37 }], [], [], [], [], [], [], [], [{ f := { a := 79, cp := 5, j := 1, c := 10, twoK := 8 }, P := 79, k := 45 }], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 79, cp := 79, j := 0, c := 79, twoK := 4 }, P := 79, k := 58 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec18_8 : FaceRec :=
  { s := 1369,
    a := [true, true, true, true, true, true, true, true, true, true, false, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true],
    f := [[], [], [], [], [], [], [], [], [], [], [{ f := { a := 79, cp := 1, j := 0, c := 1, twoK := 4 }, P := 79, k := 10 }], [], [], [], [{ f := { a := 79, cp := 1, j := 2, c := 4, twoK := 8 }, P := 79, k := 14 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 79, cp := 79, j := 0, c := 79, twoK := 4 }, P := 79, k := 35 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 79, cp := 1, j := 1, c := 2, twoK := 8 }, P := 79, k := 64 }], [], [], [], [], [], [], [], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec18_9 : FaceRec :=
  { s := 1681,
    a := [true, true, true, true, true, true, true, true, true, true, false, false, true, true, false, true, true, true, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, false, false, true, true, true, false, true, true, true, true, true, true, true, false, true, true, true, true, false, true, true, true, true, true, true, true, false, true, true, false, true, true, false, true, true, true, true, true, true, true, true, false, true, true, true],
    f := [[], [], [], [], [], [], [], [], [], [], [{ f := { a := 79, cp := 1, j := 1, c := 2, twoK := 8 }, P := 79, k := 10 }], [{ f := { a := 11, cp := 237, j := 0, c := 237, twoK := 4 }, P := 79, k := 11 }], [], [], [{ f := { a := 79, cp := 5, j := 0, c := 5, twoK := 4 }, P := 79, k := 14 }], [], [], [], [], [], [], [], [{ f := { a := 79, cp := 11, j := 0, c := 11, twoK := 4 }, P := 79, k := 22 }], [], [], [], [], [], [{ f := { a := 79, cp := 55, j := 0, c := 55, twoK := 4 }, P := 79, k := 28 }], [], [], [], [], [], [{ f := { a := 79, cp := 5, j := 2, c := 20, twoK := 8 }, P := 79, k := 34 }], [{ f := { a := 79, cp := 1, j := 0, c := 1, twoK := 4 }, P := 79, k := 35 }], [], [], [], [{ f := { a := 79, cp := 1, j := 2, c := 4, twoK := 8 }, P := 79, k := 39 }], [], [], [], [], [], [], [], [{ f := { a := 79, cp := 5, j := 1, c := 10, twoK := 8 }, P := 79, k := 47 }], [], [], [], [], [{ f := { a := 55, cp := 553, j := 1, c := 1106, twoK := 8 }, P := 79, k := 52 }], [], [], [], [], [], [], [], [{ f := { a := 11, cp := 237, j := 0, c := 237, twoK := 4 }, P := 79, k := 60 }], [], [], [{ f := { a := 79, cp := 11, j := 1, c := 22, twoK := 8 }, P := 79, k := 63 }], [], [], [{ f := { a := 79, cp := 11, j := 2, c := 44, twoK := 8 }, P := 79, k := 66 }], [], [], [], [], [], [], [], [], [{ f := { a := 79, cp := 55, j := 1, c := 110, twoK := 8 }, P := 79, k := 75 }], [], [], []] }

set_option maxRecDepth 400000 in
def rec18_10 : FaceRec :=
  { s := 1849,
    a := [true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, false, true, true, true, true, true, true, true, true, true, true, true],
    f := [[], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 79, cp := 1, j := 0, c := 1, twoK := 4 }, P := 79, k := 12 }], [], [], [], [{ f := { a := 79, cp := 1, j := 2, c := 4, twoK := 8 }, P := 79, k := 16 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 11, cp := 1185, j := 0, c := 1185, twoK := 4 }, P := 79, k := 37 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 79, cp := 1, j := 1, c := 2, twoK := 8 }, P := 79, k := 66 }], [{ f := { a := 11, cp := 1185, j := 0, c := 1185, twoK := 4 }, P := 79, k := 67 }], [], [], [], [], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec18_11 : FaceRec :=
  { s := 2041,
    a := [true, false, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, false, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, false, true, true],
    f := [[], [{ f := { a := 79, cp := 1, j := 2, c := 4, twoK := 8 }, P := 79, k := 1 }], [], [], [], [], [], [], [], [{ f := { a := 79, cp := 5, j := 1, c := 10, twoK := 8 }, P := 79, k := 9 }], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 79, cp := 79, j := 0, c := 79, twoK := 4 }, P := 79, k := 22 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 395, cp := 21, j := 0, c := 21, twoK := 4 }, P := 79, k := 50 }], [{ f := { a := 79, cp := 1, j := 1, c := 2, twoK := 8 }, P := 79, k := 51 }], [], [], [], [{ f := { a := 79, cp := 5, j := 0, c := 5, twoK := 4 }, P := 79, k := 55 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 79, cp := 5, j := 2, c := 20, twoK := 8 }, P := 79, k := 75 }], [{ f := { a := 79, cp := 1, j := 0, c := 1, twoK := 4 }, P := 79, k := 76 }], [], []] }

set_option maxRecDepth 400000 in
def rec18_12 : FaceRec :=
  { s := 2209,
    a := [true, true, false, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, false, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false],
    f := [[], [], [{ f := { a := 79, cp := 11, j := 1, c := 22, twoK := 8 }, P := 79, k := 2 }], [], [], [{ f := { a := 79, cp := 11, j := 2, c := 44, twoK := 8 }, P := 79, k := 5 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 79, cp := 1, j := 1, c := 2, twoK := 8 }, P := 79, k := 28 }], [{ f := { a := 11, cp := 237, j := 0, c := 237, twoK := 4 }, P := 79, k := 29 }], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 79, cp := 11, j := 0, c := 11, twoK := 4 }, P := 79, k := 40 }], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 79, cp := 1, j := 0, c := 1, twoK := 4 }, P := 79, k := 53 }], [], [], [], [{ f := { a := 79, cp := 1, j := 2, c := 4, twoK := 8 }, P := 79, k := 57 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 11, cp := 237, j := 0, c := 237, twoK := 4 }, P := 79, k := 78 }]] }

set_option maxRecDepth 400000 in
def rec18_13 : FaceRec :=
  { s := 2521,
    a := [true, true, true, false, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, false],
    f := [[], [], [], [{ f := { a := 79, cp := 1, j := 2, c := 4, twoK := 8 }, P := 79, k := 3 }], [], [], [], [], [], [], [], [{ f := { a := 79, cp := 5, j := 1, c := 10, twoK := 8 }, P := 79, k := 11 }], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 79, cp := 79, j := 0, c := 79, twoK := 4 }, P := 79, k := 24 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 79, cp := 1, j := 1, c := 2, twoK := 8 }, P := 79, k := 53 }], [], [], [], [{ f := { a := 79, cp := 5, j := 0, c := 5, twoK := 4 }, P := 79, k := 57 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 79, cp := 5, j := 2, c := 20, twoK := 8 }, P := 79, k := 77 }], [{ f := { a := 79, cp := 1, j := 0, c := 1, twoK := 4 }, P := 79, k := 78 }]] }

set_option maxRecDepth 400000 in
def rec18_14 : FaceRec :=
  { s := 2641,
    a := [true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, false, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, false, false, true, true, true, false, true, true, true, true, true, true, true, false, true, true, true, true, false, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true],
    f := [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 79, cp := 1, j := 1, c := 2, twoK := 8 }, P := 79, k := 14 }], [], [], [], [{ f := { a := 79, cp := 5, j := 0, c := 5, twoK := 4 }, P := 79, k := 18 }], [], [], [], [], [], [], [], [{ f := { a := 395, cp := 11, j := 0, c := 11, twoK := 4 }, P := 79, k := 26 }], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 79, cp := 5, j := 2, c := 20, twoK := 8 }, P := 79, k := 38 }], [{ f := { a := 79, cp := 1, j := 0, c := 1, twoK := 4 }, P := 79, k := 39 }], [], [], [], [{ f := { a := 79, cp := 1, j := 2, c := 4, twoK := 8 }, P := 79, k := 43 }], [], [], [], [], [], [], [], [{ f := { a := 79, cp := 5, j := 1, c := 10, twoK := 8 }, P := 79, k := 51 }], [], [], [], [], [{ f := { a := 55, cp := 79, j := 2, c := 316, twoK := 8 }, P := 79, k := 56 }], [], [], [], [], [], [], [], [{ f := { a := 55, cp := 79, j := 2, c := 316, twoK := 8 }, P := 79, k := 64 }], [], [], [], [], [], [], [], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec18_15 : FaceRec :=
  { s := 2689,
    a := [true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false],
    f := [[], [{ f := { a := 79, cp := 79, j := 0, c := 79, twoK := 4 }, P := 79, k := 1 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 79, cp := 1, j := 1, c := 2, twoK := 8 }, P := 79, k := 30 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 79, cp := 1, j := 0, c := 1, twoK := 4 }, P := 79, k := 55 }], [], [], [], [{ f := { a := 79, cp := 1, j := 2, c := 4, twoK := 8 }, P := 79, k := 59 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 231, cp := 395, j := 2, c := 1580, twoK := 8 }, P := 79, k := 78 }]] }

set_option maxRecDepth 400000 in
def rec18_16 : FaceRec :=
  { s := 2809,
    a := [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, false, true, true, true, true, true, true, true],
    f := [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 79, cp := 1, j := 0, c := 1, twoK := 4 }, P := 79, k := 16 }], [], [], [], [{ f := { a := 79, cp := 1, j := 2, c := 4, twoK := 8 }, P := 79, k := 20 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 231, cp := 395, j := 0, c := 395, twoK := 4 }, P := 79, k := 39 }], [], [{ f := { a := 11, cp := 395, j := 0, c := 395, twoK := 4 }, P := 79, k := 41 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 79, cp := 1, j := 1, c := 2, twoK := 8 }, P := 79, k := 70 }], [{ f := { a := 11, cp := 395, j := 0, c := 395, twoK := 4 }, P := 79, k := 71 }], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec18_17 : FaceRec :=
  { s := 3361,
    a := [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, false, true, true, true, false, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true],
    f := [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 79, cp := 1, j := 1, c := 2, twoK := 8 }, P := 79, k := 17 }], [], [], [], [{ f := { a := 79, cp := 5, j := 0, c := 5, twoK := 4 }, P := 79, k := 21 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 79, cp := 5, j := 2, c := 20, twoK := 8 }, P := 79, k := 41 }], [{ f := { a := 79, cp := 1, j := 0, c := 1, twoK := 4 }, P := 79, k := 42 }], [], [], [], [{ f := { a := 79, cp := 1, j := 2, c := 4, twoK := 8 }, P := 79, k := 46 }], [], [], [], [], [], [], [], [{ f := { a := 79, cp := 5, j := 1, c := 10, twoK := 8 }, P := 79, k := 54 }], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 79, cp := 79, j := 0, c := 79, twoK := 4 }, P := 79, k := 67 }], [], [], [], [], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec18_18 : FaceRec :=
  { s := 3481,
    a := [true, true, false, false, true, true, true, false, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true],
    f := [[], [], [{ f := { a := 79, cp := 5, j := 2, c := 20, twoK := 8 }, P := 79, k := 2 }], [{ f := { a := 79, cp := 1, j := 0, c := 1, twoK := 4 }, P := 79, k := 3 }], [], [], [], [{ f := { a := 79, cp := 1, j := 2, c := 4, twoK := 8 }, P := 79, k := 7 }], [], [], [], [], [], [], [], [{ f := { a := 79, cp := 5, j := 1, c := 10, twoK := 8 }, P := 79, k := 15 }], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 79, cp := 79, j := 0, c := 79, twoK := 4 }, P := 79, k := 28 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 79, cp := 1, j := 1, c := 2, twoK := 8 }, P := 79, k := 57 }], [], [], [], [{ f := { a := 79, cp := 5, j := 0, c := 5, twoK := 4 }, P := 79, k := 61 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec18_19 : FaceRec :=
  { s := 3529,
    a := [true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, false, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, false, true, true, true, true],
    f := [[], [], [], [], [], [], [{ f := { a := 79, cp := 11, j := 0, c := 11, twoK := 4 }, P := 79, k := 6 }], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 79, cp := 1, j := 0, c := 1, twoK := 4 }, P := 79, k := 19 }], [], [], [], [{ f := { a := 79, cp := 1, j := 2, c := 4, twoK := 8 }, P := 79, k := 23 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 11, cp := 237, j := 0, c := 237, twoK := 4 }, P := 79, k := 44 }], [], [], [{ f := { a := 79, cp := 11, j := 1, c := 22, twoK := 8 }, P := 79, k := 47 }], [], [], [{ f := { a := 79, cp := 11, j := 2, c := 44, twoK := 8 }, P := 79, k := 50 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 79, cp := 1, j := 1, c := 2, twoK := 8 }, P := 79, k := 73 }], [{ f := { a := 11, cp := 237, j := 0, c := 237, twoK := 4 }, P := 79, k := 74 }], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec18_20 : FaceRec :=
  { s := 3721,
    a := [true, true, true, false, false, true, true, true, false, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, false, false, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true],
    f := [[], [], [], [{ f := { a := 79, cp := 5, j := 2, c := 20, twoK := 8 }, P := 79, k := 3 }], [{ f := { a := 79, cp := 1, j := 0, c := 1, twoK := 4 }, P := 79, k := 4 }], [], [], [], [{ f := { a := 79, cp := 1, j := 2, c := 4, twoK := 8 }, P := 79, k := 8 }], [], [], [], [], [], [], [], [{ f := { a := 79, cp := 5, j := 1, c := 10, twoK := 8 }, P := 79, k := 16 }], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 11, cp := 79, j := 0, c := 79, twoK := 4 }, P := 79, k := 29 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 395, cp := 21, j := 0, c := 21, twoK := 4 }, P := 79, k := 57 }], [{ f := { a := 79, cp := 1, j := 1, c := 2, twoK := 8 }, P := 79, k := 58 }], [{ f := { a := 11, cp := 79, j := 0, c := 79, twoK := 4 }, P := 79, k := 59 }], [], [], [{ f := { a := 79, cp := 5, j := 0, c := 5, twoK := 4 }, P := 79, k := 62 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec18_21 : FaceRec :=
  { s := 4321,
    a := [true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, false, false, true, true, false, true, true, true, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, false, false, true, true, true, false, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, false, true, true, false, true],
    f := [[], [], [], [], [], [], [], [{ f := { a := 79, cp := 55, j := 1, c := 110, twoK := 8 }, P := 79, k := 7 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 79, cp := 1, j := 1, c := 2, twoK := 8 }, P := 79, k := 21 }], [{ f := { a := 11, cp := 237, j := 0, c := 237, twoK := 4 }, P := 79, k := 22 }], [], [], [{ f := { a := 79, cp := 5, j := 0, c := 5, twoK := 4 }, P := 79, k := 25 }], [], [], [], [], [], [], [], [{ f := { a := 79, cp := 11, j := 0, c := 11, twoK := 4 }, P := 79, k := 33 }], [], [], [], [], [], [{ f := { a := 79, cp := 55, j := 0, c := 55, twoK := 4 }, P := 79, k := 39 }], [], [], [], [], [], [{ f := { a := 79, cp := 5, j := 2, c := 20, twoK := 8 }, P := 79, k := 45 }], [{ f := { a := 79, cp := 1, j := 0, c := 1, twoK := 4 }, P := 79, k := 46 }], [], [], [], [{ f := { a := 79, cp := 1, j := 2, c := 4, twoK := 8 }, P := 79, k := 50 }], [], [], [], [], [], [], [], [{ f := { a := 79, cp := 5, j := 1, c := 10, twoK := 8 }, P := 79, k := 58 }], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 11, cp := 237, j := 0, c := 237, twoK := 4 }, P := 79, k := 71 }], [], [], [{ f := { a := 79, cp := 11, j := 1, c := 22, twoK := 8 }, P := 79, k := 74 }], [], [], [{ f := { a := 79, cp := 11, j := 2, c := 44, twoK := 8 }, P := 79, k := 77 }], []] }

set_option maxRecDepth 400000 in
def rec18_22 : FaceRec :=
  { s := 4489,
    a := [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, false],
    f := [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 79, cp := 1, j := 0, c := 1, twoK := 4 }, P := 79, k := 23 }], [], [], [], [{ f := { a := 79, cp := 1, j := 2, c := 4, twoK := 8 }, P := 79, k := 27 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 11, cp := 1185, j := 0, c := 1185, twoK := 4 }, P := 79, k := 48 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 79, cp := 1, j := 1, c := 2, twoK := 8 }, P := 79, k := 77 }], [{ f := { a := 11, cp := 1185, j := 0, c := 1185, twoK := 4 }, P := 79, k := 78 }]] }

set_option maxRecDepth 400000 in
def rec18_23 : FaceRec :=
  { s := 5041,
    a := [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, false, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, false, true, true, true, false, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true],
    f := [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 79, cp := 1, j := 1, c := 2, twoK := 8 }, P := 79, k := 24 }], [{ f := { a := 11, cp := 79, j := 0, c := 79, twoK := 4 }, P := 79, k := 25 }], [], [], [{ f := { a := 79, cp := 5, j := 0, c := 5, twoK := 4 }, P := 79, k := 28 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 79, cp := 5, j := 2, c := 20, twoK := 8 }, P := 79, k := 48 }], [{ f := { a := 79, cp := 1, j := 0, c := 1, twoK := 4 }, P := 79, k := 49 }], [], [], [], [{ f := { a := 79, cp := 1, j := 2, c := 4, twoK := 8 }, P := 79, k := 53 }], [], [], [], [], [], [], [], [{ f := { a := 79, cp := 5, j := 1, c := 10, twoK := 8 }, P := 79, k := 61 }], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 11, cp := 79, j := 0, c := 79, twoK := 4 }, P := 79, k := 74 }], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec18_24 : FaceRec :=
  { s := 5161,
    a := [true, true, true, true, true, true, true, true, true, false, false, true, true, true, false, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, false, true, true, true, true, true, true, true, true, true, true],
    f := [[], [], [], [], [], [], [], [], [], [{ f := { a := 79, cp := 5, j := 2, c := 20, twoK := 8 }, P := 79, k := 9 }], [{ f := { a := 79, cp := 1, j := 0, c := 1, twoK := 4 }, P := 79, k := 10 }], [], [], [], [{ f := { a := 79, cp := 1, j := 2, c := 4, twoK := 8 }, P := 79, k := 14 }], [], [], [], [], [], [], [], [{ f := { a := 79, cp := 5, j := 1, c := 10, twoK := 8 }, P := 79, k := 22 }], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 79, cp := 79, j := 0, c := 79, twoK := 4 }, P := 79, k := 35 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 79, cp := 1, j := 1, c := 2, twoK := 8 }, P := 79, k := 64 }], [], [], [], [{ f := { a := 79, cp := 5, j := 0, c := 5, twoK := 4 }, P := 79, k := 68 }], [], [], [], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec18_25 : FaceRec :=
  { s := 5329,
    a := [true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, false, true, true, true, true, true, true, true, true],
    f := [[], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 79, cp := 79, j := 0, c := 79, twoK := 4 }, P := 79, k := 12 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 79, cp := 1, j := 1, c := 2, twoK := 8 }, P := 79, k := 41 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 79, cp := 1, j := 0, c := 1, twoK := 4 }, P := 79, k := 66 }], [], [], [], [{ f := { a := 79, cp := 1, j := 2, c := 4, twoK := 8 }, P := 79, k := 70 }], [], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec18_26 : FaceRec :=
  { s := 5569,
    a := [true, true, true, true, true, false, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, false, true, true, true, true, true, true, true],
    f := [[], [], [], [], [], [{ f := { a := 55, cp := 79, j := 0, c := 79, twoK := 4 }, P := 79, k := 5 }], [], [], [], [], [], [], [], [{ f := { a := 11, cp := 79, j := 0, c := 79, twoK := 4 }, P := 79, k := 13 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 79, cp := 1, j := 1, c := 2, twoK := 8 }, P := 79, k := 42 }], [{ f := { a := 11, cp := 79, j := 0, c := 79, twoK := 4 }, P := 79, k := 43 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 79, cp := 1, j := 0, c := 1, twoK := 4 }, P := 79, k := 67 }], [], [], [], [{ f := { a := 79, cp := 1, j := 2, c := 4, twoK := 8 }, P := 79, k := 71 }], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec18_27 : FaceRec :=
  { s := 6001,
    a := [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, false, true, true, true, false, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, false],
    f := [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 79, cp := 1, j := 1, c := 2, twoK := 8 }, P := 79, k := 28 }], [], [], [], [{ f := { a := 79, cp := 5, j := 0, c := 5, twoK := 4 }, P := 79, k := 32 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 79, cp := 5, j := 2, c := 20, twoK := 8 }, P := 79, k := 52 }], [{ f := { a := 79, cp := 1, j := 0, c := 1, twoK := 4 }, P := 79, k := 53 }], [], [], [], [{ f := { a := 79, cp := 1, j := 2, c := 4, twoK := 8 }, P := 79, k := 57 }], [], [], [], [], [], [], [], [{ f := { a := 79, cp := 5, j := 1, c := 10, twoK := 8 }, P := 79, k := 65 }], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 79, cp := 79, j := 0, c := 79, twoK := 4 }, P := 79, k := 78 }]] }

set_option maxRecDepth 400000 in
def rec18_28 : FaceRec :=
  { s := 6169,
    a := [true, true, true, true, true, false, false, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, false, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true],
    f := [[], [], [], [], [], [{ f := { a := 79, cp := 1, j := 1, c := 2, twoK := 8 }, P := 79, k := 5 }], [{ f := { a := 11, cp := 237, j := 0, c := 237, twoK := 4 }, P := 79, k := 6 }], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 79, cp := 11, j := 0, c := 11, twoK := 4 }, P := 79, k := 17 }], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 79, cp := 1, j := 0, c := 1, twoK := 4 }, P := 79, k := 30 }], [], [], [], [{ f := { a := 79, cp := 1, j := 2, c := 4, twoK := 8 }, P := 79, k := 34 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 11, cp := 237, j := 0, c := 237, twoK := 4 }, P := 79, k := 55 }], [], [], [{ f := { a := 79, cp := 11, j := 1, c := 22, twoK := 8 }, P := 79, k := 58 }], [], [], [{ f := { a := 79, cp := 11, j := 2, c := 44, twoK := 8 }, P := 79, k := 61 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec18_29 : FaceRec :=
  { s := 6241,
    a := [false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, false, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, false, true, true, true, false, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true],
    f := [[{ f := { a := 79, cp := 79, j := 0, c := 79, twoK := 4 }, P := 79, k := 0 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 395, cp := 21, j := 0, c := 21, twoK := 4 }, P := 79, k := 28 }], [{ f := { a := 79, cp := 1, j := 1, c := 2, twoK := 8 }, P := 79, k := 29 }], [], [], [], [{ f := { a := 79, cp := 5, j := 0, c := 5, twoK := 4 }, P := 79, k := 33 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 79, cp := 5, j := 2, c := 20, twoK := 8 }, P := 79, k := 53 }], [{ f := { a := 79, cp := 1, j := 0, c := 1, twoK := 4 }, P := 79, k := 54 }], [], [], [], [{ f := { a := 79, cp := 1, j := 2, c := 4, twoK := 8 }, P := 79, k := 58 }], [], [], [], [], [], [], [], [{ f := { a := 79, cp := 5, j := 1, c := 10, twoK := 8 }, P := 79, k := 66 }], [], [], [], [], [], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec18_30 : FaceRec :=
  { s := 6889,
    a := [true, true, true, true, true, true, true, true, false, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true],
    f := [[], [], [], [], [], [], [], [], [{ f := { a := 79, cp := 1, j := 1, c := 2, twoK := 8 }, P := 79, k := 8 }], [{ f := { a := 11, cp := 79, j := 0, c := 79, twoK := 4 }, P := 79, k := 9 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 79, cp := 1, j := 0, c := 1, twoK := 4 }, P := 79, k := 33 }], [], [], [], [{ f := { a := 79, cp := 1, j := 2, c := 4, twoK := 8 }, P := 79, k := 37 }], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 55, cp := 79, j := 0, c := 79, twoK := 4 }, P := 79, k := 50 }], [], [], [], [], [], [], [], [{ f := { a := 11, cp := 79, j := 0, c := 79, twoK := 4 }, P := 79, k := 58 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec18_31 : FaceRec :=
  { s := 7561,
    a := [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, false, true, true, true, false, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, false],
    f := [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 79, cp := 5, j := 2, c := 20, twoK := 8 }, P := 79, k := 19 }], [{ f := { a := 79, cp := 1, j := 0, c := 1, twoK := 4 }, P := 79, k := 20 }], [], [], [], [{ f := { a := 79, cp := 1, j := 2, c := 4, twoK := 8 }, P := 79, k := 24 }], [], [], [], [], [], [], [], [{ f := { a := 79, cp := 5, j := 1, c := 10, twoK := 8 }, P := 79, k := 32 }], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 79, cp := 79, j := 0, c := 79, twoK := 4 }, P := 79, k := 45 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 79, cp := 1, j := 1, c := 2, twoK := 8 }, P := 79, k := 74 }], [], [], [], [{ f := { a := 79, cp := 5, j := 0, c := 5, twoK := 4 }, P := 79, k := 78 }]] }

set_option maxRecDepth 400000 in
def rec18_32 : FaceRec :=
  { s := 7681,
    a := [true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, false, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, false, true, true, true, false, true, true, true, true, true, true, true, false, true, true, true, true, true, true],
    f := [[], [], [], [], [], [], [{ f := { a := 11, cp := 79, j := 0, c := 79, twoK := 4 }, P := 79, k := 6 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 79, cp := 1, j := 1, c := 2, twoK := 8 }, P := 79, k := 35 }], [{ f := { a := 11, cp := 79, j := 0, c := 79, twoK := 4 }, P := 79, k := 36 }], [], [], [{ f := { a := 79, cp := 5, j := 0, c := 5, twoK := 4 }, P := 79, k := 39 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 79, cp := 5, j := 2, c := 20, twoK := 8 }, P := 79, k := 59 }], [{ f := { a := 79, cp := 1, j := 0, c := 1, twoK := 4 }, P := 79, k := 60 }], [], [], [], [{ f := { a := 79, cp := 1, j := 2, c := 4, twoK := 8 }, P := 79, k := 64 }], [], [], [], [], [], [], [], [{ f := { a := 79, cp := 5, j := 1, c := 10, twoK := 8 }, P := 79, k := 72 }], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec18_33 : FaceRec :=
  { s := 7921,
    a := [true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, false, true, true, true, false, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, false, false, true, true, true, false, true, true, true, true, true, true, true, false, true, true, true, true, false],
    f := [[], [], [], [], [], [], [], [{ f := { a := 55, cp := 79, j := 2, c := 316, twoK := 8 }, P := 79, k := 7 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 395, cp := 21, j := 0, c := 21, twoK := 4 }, P := 79, k := 35 }], [{ f := { a := 79, cp := 1, j := 1, c := 2, twoK := 8 }, P := 79, k := 36 }], [], [], [], [{ f := { a := 79, cp := 5, j := 0, c := 5, twoK := 4 }, P := 79, k := 40 }], [], [], [], [], [], [], [], [{ f := { a := 395, cp := 11, j := 0, c := 11, twoK := 4 }, P := 79, k := 48 }], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 79, cp := 5, j := 2, c := 20, twoK := 8 }, P := 79, k := 60 }], [{ f := { a := 79, cp := 1, j := 0, c := 1, twoK := 4 }, P := 79, k := 61 }], [], [], [], [{ f := { a := 79, cp := 1, j := 2, c := 4, twoK := 8 }, P := 79, k := 65 }], [], [], [], [], [], [], [], [{ f := { a := 79, cp := 5, j := 1, c := 10, twoK := 8 }, P := 79, k := 73 }], [], [], [], [], [{ f := { a := 55, cp := 79, j := 2, c := 316, twoK := 8 }, P := 79, k := 78 }]] }

set_option maxRecDepth 400000 in
def rec18_34 : FaceRec :=
  { s := 8089,
    a := [true, true, true, true, true, true, true, true, true, true, true, true, true, false, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true],
    f := [[], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 79, cp := 1, j := 1, c := 2, twoK := 8 }, P := 79, k := 13 }], [{ f := { a := 11, cp := 395, j := 0, c := 395, twoK := 4 }, P := 79, k := 14 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 79, cp := 1, j := 0, c := 1, twoK := 4 }, P := 79, k := 38 }], [], [], [], [{ f := { a := 79, cp := 1, j := 2, c := 4, twoK := 8 }, P := 79, k := 42 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 11, cp := 395, j := 0, c := 395, twoK := 4 }, P := 79, k := 63 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec18_35 : FaceRec :=
  { s := 8761,
    a := [false, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, false, true, true, true, false, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false],
    f := [[{ f := { a := 79, cp := 1, j := 1, c := 2, twoK := 8 }, P := 79, k := 0 }], [], [], [], [{ f := { a := 79, cp := 5, j := 0, c := 5, twoK := 4 }, P := 79, k := 4 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 79, cp := 5, j := 2, c := 20, twoK := 8 }, P := 79, k := 24 }], [{ f := { a := 79, cp := 1, j := 0, c := 1, twoK := 4 }, P := 79, k := 25 }], [], [], [], [{ f := { a := 79, cp := 1, j := 2, c := 4, twoK := 8 }, P := 79, k := 29 }], [], [], [], [], [], [], [], [{ f := { a := 79, cp := 5, j := 1, c := 10, twoK := 8 }, P := 79, k := 37 }], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 79, cp := 79, j := 0, c := 79, twoK := 4 }, P := 79, k := 50 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 395, cp := 21, j := 0, c := 21, twoK := 4 }, P := 79, k := 78 }]] }

/-- The thirty six records of the prime 79. -/
def data18 : List FaceRec :=
  [rec18_0, rec18_1, rec18_2, rec18_3, rec18_4, rec18_5, rec18_6, rec18_7, rec18_8, rec18_9, rec18_10, rec18_11, rec18_12, rec18_13, rec18_14, rec18_15, rec18_16, rec18_17, rec18_18, rec18_19, rec18_20, rec18_21, rec18_22, rec18_23, rec18_24, rec18_25, rec18_26, rec18_27, rec18_28, rec18_29, rec18_30, rec18_31, rec18_32, rec18_33, rec18_34, rec18_35]

/-- The modulus of stage 18: 9240 * 1392919812701590003419517123. -/
def M18 : Nat := 9240 * 1392919812701590003419517123

-- Every base class has a record.
set_option maxRecDepth 400000 in
theorem data18_classes : ∀ s ∈ residualClasses, ∃ e ∈ data18, e.s = s := by
  decide

-- Every residue that is not allowed stores a progression with period 79 and
-- offset the residue.
set_option maxRecDepth 400000 in
theorem data18_cells : ∀ e ∈ data18, ∀ t < 79, e.a.getD t false = false →
    ∃ g, g ∈ e.f.getD t ([] : List Nine.Stage4Data.Prog4) ∧ g.P = 79 ∧ g.k = t := by
  decide

-- The facts of every stored face progression.
set_option maxRecDepth 400000 in
theorem data18_facts : ∀ e ∈ data18, ∀ c ∈ e.f, ∀ g ∈ c, FaceFacts 79 e.s g := by
  decide

-- The tables hold 2576 allowed residues and the records store 268
-- face progressions.
set_option maxRecDepth 400000 in
theorem counts18 :
    (data18.flatMap (fun e => e.a)).count true = 2576 ∧
      (data18.flatMap (fun e => e.f.flatMap id)).length = 268 := by
  decide

/-- An integer is undecided after stage 18 when it is undecided after stage
    17 and the residue of its index modulo 79 is allowed. -/
def Residual18 (n : Nat) : Prop :=
  Residual17 n ∧ InFaceTables data18 79 M18 n = true

/-- The cover of stage 18. -/
theorem reduce18 (n : Nat) (hn : 2 ≤ n) (h : ¬ Residual18 n) : Solvable n :=
  face_stage Residual17 reduce17 79 1392919812701590003419517123 M18 (by decide) (by decide) (by decide) (by decide)
    data18 data18_classes data18_cells data18_facts n hn h

/-- A least counterexample is undecided after stage 18. -/
theorem least18 (n : Nat) (hn : 2 ≤ n) (h : ¬ Solvable n) (_hmin : ∀ m, 2 ≤ m → m < n → Solvable m) :
    Residual18 n :=
  Classical.byContradiction (fun hc => h (reduce18 n hn hc))

#print axioms data18_classes
#print axioms data18_cells
#print axioms data18_facts
#print axioms counts18
#print axioms reduce18
#print axioms least18

end Nine.Stage18
