import Proofs.Stage20

/- Stage 21: the prime 97 by faces (Proofs/Faces.lean).

   The records store 147 face progressions and the tables hold 3345
   allowed residues modulo 97. An integer is undecided after stage 21 when it
   is undecided after stage 20 and the residue of its index modulo 97 is
   allowed for its base class. Every integer at least two that is not undecided
   after stage 21 is solvable, and a least counterexample is undecided after
   stage 21. Every statement is unconditional. -/
namespace Nine.Stage21
open Nine.Fractions Nine.Straus Nine.Cover Nine.Faces Nine.Stage4Data Nine.Stage20

-- The thirty six records of the prime 97.
set_option maxRecDepth 400000 in
def rec21_0 : FaceRec :=
  { s := 1,
    a := [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true],
    f := [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 7, cp := 97, j := 1, c := 194, twoK := 8 }, P := 97, k := 31 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 7, cp := 97, j := 1, c := 194, twoK := 8 }, P := 97, k := 54 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 679, cp := 5, j := 0, c := 5, twoK := 4 }, P := 97, k := 69 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec21_1 : FaceRec :=
  { s := 169,
    a := [true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true],
    f := [[], [{ f := { a := 7, cp := 97, j := 1, c := 194, twoK := 8 }, P := 97, k := 1 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 7, cp := 97, j := 1, c := 194, twoK := 8 }, P := 97, k := 24 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 291, cp := 5, j := 0, c := 5, twoK := 4 }, P := 97, k := 39 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 15, cp := 97, j := 1, c := 194, twoK := 8 }, P := 97, k := 78 }], [], [], [], [], [], [], [], [], [], [{ f := { a := 1455, cp := 7, j := 1, c := 14, twoK := 8 }, P := 97, k := 88 }], [], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec21_2 : FaceRec :=
  { s := 289,
    a := [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true],
    f := [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 15, cp := 97, j := 1, c := 194, twoK := 8 }, P := 97, k := 15 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 7, cp := 97, j := 2, c := 388, twoK := 8 }, P := 97, k := 35 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 7, cp := 97, j := 2, c := 388, twoK := 8 }, P := 97, k := 58 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 291, cp := 5, j := 0, c := 5, twoK := 4 }, P := 97, k := 73 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec21_3 : FaceRec :=
  { s := 361,
    a := [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true],
    f := [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 7, cp := 97, j := 0, c := 97, twoK := 4 }, P := 97, k := 36 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 7, cp := 97, j := 0, c := 97, twoK := 4 }, P := 97, k := 59 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 679, cp := 5, j := 2, c := 20, twoK := 8 }, P := 97, k := 91 }], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec21_4 : FaceRec :=
  { s := 529,
    a := [true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true],
    f := [[], [], [], [], [], [], [{ f := { a := 7, cp := 97, j := 0, c := 97, twoK := 4 }, P := 97, k := 6 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 7, cp := 97, j := 0, c := 97, twoK := 4 }, P := 97, k := 29 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 291, cp := 5, j := 0, c := 5, twoK := 4 }, P := 97, k := 44 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 15, cp := 97, j := 1, c := 194, twoK := 8 }, P := 97, k := 83 }], [], [], [], [], [], [], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec21_5 : FaceRec :=
  { s := 841,
    a := [true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true],
    f := [[], [{ f := { a := 7, cp := 97, j := 1, c := 194, twoK := 8 }, P := 97, k := 1 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 679, cp := 5, j := 0, c := 5, twoK := 4 }, P := 97, k := 16 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 231, cp := 97, j := 1, c := 194, twoK := 8 }, P := 97, k := 58 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 7, cp := 97, j := 1, c := 194, twoK := 8 }, P := 97, k := 75 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec21_6 : FaceRec :=
  { s := 961,
    a := [true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true],
    f := [[], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 7, cp := 97, j := 2, c := 388, twoK := 8 }, P := 97, k := 12 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 7, cp := 97, j := 2, c := 388, twoK := 8 }, P := 97, k := 35 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 679, cp := 5, j := 1, c := 10, twoK := 8 }, P := 97, k := 88 }], [], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec21_7 : FaceRec :=
  { s := 1201,
    a := [true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true],
    f := [[], [], [], [], [], [], [{ f := { a := 7, cp := 97, j := 0, c := 97, twoK := 4 }, P := 97, k := 6 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 11, cp := 291, j := 0, c := 291, twoK := 4 }, P := 97, k := 33 }], [], [], [], [], [{ f := { a := 679, cp := 5, j := 2, c := 20, twoK := 8 }, P := 97, k := 38 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 7, cp := 97, j := 0, c := 97, twoK := 4 }, P := 97, k := 80 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec21_8 : FaceRec :=
  { s := 1369,
    a := [true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true],
    f := [[], [], [], [], [], [], [], [], [], [{ f := { a := 55, cp := 97, j := 1, c := 194, twoK := 8 }, P := 97, k := 9 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 15, cp := 97, j := 1, c := 194, twoK := 8 }, P := 97, k := 30 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 1067, cp := 7, j := 0, c := 7, twoK := 4 }, P := 97, k := 45 }], [], [], [], [], [{ f := { a := 7, cp := 97, j := 0, c := 97, twoK := 4 }, P := 97, k := 50 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 7, cp := 97, j := 0, c := 97, twoK := 4 }, P := 97, k := 73 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 291, cp := 5, j := 0, c := 5, twoK := 4 }, P := 97, k := 88 }], [], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec21_9 : FaceRec :=
  { s := 1681,
    a := [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true],
    f := [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 7, cp := 97, j := 1, c := 194, twoK := 8 }, P := 97, k := 22 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 7, cp := 97, j := 1, c := 194, twoK := 8 }, P := 97, k := 45 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 679, cp := 5, j := 0, c := 5, twoK := 4 }, P := 97, k := 60 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec21_10 : FaceRec :=
  { s := 1849,
    a := [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true],
    f := [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 7, cp := 97, j := 1, c := 194, twoK := 8 }, P := 97, k := 15 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 291, cp := 5, j := 0, c := 5, twoK := 4 }, P := 97, k := 30 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 55, cp := 679, j := 0, c := 679, twoK := 4 }, P := 97, k := 48 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 15, cp := 97, j := 1, c := 194, twoK := 8 }, P := 97, k := 69 }], [], [], [], [], [], [], [], [], [], [{ f := { a := 1455, cp := 7, j := 1, c := 14, twoK := 8 }, P := 97, k := 79 }], [], [], [], [], [], [], [], [], [], [{ f := { a := 7, cp := 97, j := 1, c := 194, twoK := 8 }, P := 97, k := 89 }], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec21_11 : FaceRec :=
  { s := 2041,
    a := [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true],
    f := [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 7, cp := 97, j := 0, c := 97, twoK := 4 }, P := 97, k := 27 }], [], [], [], [], [], [{ f := { a := 291, cp := 11, j := 0, c := 11, twoK := 4 }, P := 97, k := 33 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 7, cp := 97, j := 0, c := 97, twoK := 4 }, P := 97, k := 50 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 679, cp := 5, j := 2, c := 20, twoK := 8 }, P := 97, k := 82 }], [], [], [], [], [], [], [], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec21_12 : FaceRec :=
  { s := 2209,
    a := [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true],
    f := [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 7, cp := 97, j := 0, c := 97, twoK := 4 }, P := 97, k := 20 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 291, cp := 5, j := 0, c := 5, twoK := 4 }, P := 97, k := 35 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 15, cp := 97, j := 1, c := 194, twoK := 8 }, P := 97, k := 74 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 7, cp := 97, j := 0, c := 97, twoK := 4 }, P := 97, k := 94 }], [], []] }

set_option maxRecDepth 400000 in
def rec21_13 : FaceRec :=
  { s := 2521,
    a := [true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true],
    f := [[], [], [], [], [], [], [], [{ f := { a := 679, cp := 5, j := 0, c := 5, twoK := 4 }, P := 97, k := 7 }], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 11, cp := 291, j := 0, c := 291, twoK := 4 }, P := 97, k := 19 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 7, cp := 97, j := 1, c := 194, twoK := 8 }, P := 97, k := 66 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 7, cp := 97, j := 1, c := 194, twoK := 8 }, P := 97, k := 89 }], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec21_14 : FaceRec :=
  { s := 2641,
    a := [true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true],
    f := [[], [], [], [{ f := { a := 7, cp := 97, j := 2, c := 388, twoK := 8 }, P := 97, k := 3 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 7, cp := 97, j := 2, c := 388, twoK := 8 }, P := 97, k := 26 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 679, cp := 5, j := 1, c := 10, twoK := 8 }, P := 97, k := 79 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec21_15 : FaceRec :=
  { s := 2689,
    a := [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, false, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true],
    f := [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 15, cp := 97, j := 1, c := 194, twoK := 8 }, P := 97, k := 16 }], [], [], [{ f := { a := 231, cp := 97, j := 1, c := 194, twoK := 8 }, P := 97, k := 19 }], [], [], [], [], [], [], [{ f := { a := 1455, cp := 7, j := 1, c := 14, twoK := 8 }, P := 97, k := 26 }], [], [], [], [], [], [], [], [], [], [{ f := { a := 7, cp := 97, j := 1, c := 194, twoK := 8 }, P := 97, k := 36 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 7, cp := 97, j := 1, c := 194, twoK := 8 }, P := 97, k := 59 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 291, cp := 5, j := 0, c := 5, twoK := 4 }, P := 97, k := 74 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 55, cp := 97, j := 1, c := 194, twoK := 8 }, P := 97, k := 92 }], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec21_16 : FaceRec :=
  { s := 2809,
    a := [true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true],
    f := [[], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 291, cp := 5, j := 0, c := 5, twoK := 4 }, P := 97, k := 11 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 15, cp := 97, j := 1, c := 194, twoK := 8 }, P := 97, k := 50 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 7, cp := 97, j := 2, c := 388, twoK := 8 }, P := 97, k := 70 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 7, cp := 97, j := 2, c := 388, twoK := 8 }, P := 97, k := 93 }], [], [], []] }

set_option maxRecDepth 400000 in
def rec21_17 : FaceRec :=
  { s := 3361,
    a := [true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true],
    f := [[], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 7, cp := 97, j := 1, c := 194, twoK := 8 }, P := 97, k := 13 }], [], [], [], [], [], [{ f := { a := 291, cp := 11, j := 0, c := 11, twoK := 4 }, P := 97, k := 19 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 7, cp := 97, j := 1, c := 194, twoK := 8 }, P := 97, k := 36 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 679, cp := 5, j := 0, c := 5, twoK := 4 }, P := 97, k := 51 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec21_18 : FaceRec :=
  { s := 3481,
    a := [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true],
    f := [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 679, cp := 5, j := 1, c := 10, twoK := 8 }, P := 97, k := 26 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 7, cp := 97, j := 2, c := 388, twoK := 8 }, P := 97, k := 47 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 7, cp := 97, j := 2, c := 388, twoK := 8 }, P := 97, k := 70 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec21_19 : FaceRec :=
  { s := 3529,
    a := [true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true],
    f := [[], [], [], [], [], [], [{ f := { a := 7, cp := 97, j := 1, c := 194, twoK := 8 }, P := 97, k := 6 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 291, cp := 5, j := 0, c := 5, twoK := 4 }, P := 97, k := 21 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 15, cp := 97, j := 1, c := 194, twoK := 8 }, P := 97, k := 60 }], [], [], [], [], [], [], [], [], [], [{ f := { a := 1455, cp := 7, j := 1, c := 14, twoK := 8 }, P := 97, k := 70 }], [], [], [], [], [], [], [], [], [], [{ f := { a := 7, cp := 97, j := 1, c := 194, twoK := 8 }, P := 97, k := 80 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec21_20 : FaceRec :=
  { s := 3721,
    a := [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true],
    f := [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 7, cp := 97, j := 0, c := 97, twoK := 4 }, P := 97, k := 18 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 7, cp := 97, j := 0, c := 97, twoK := 4 }, P := 97, k := 41 }], [], [], [], [], [], [], [{ f := { a := 679, cp := 55, j := 0, c := 55, twoK := 4 }, P := 97, k := 48 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 679, cp := 5, j := 2, c := 20, twoK := 8 }, P := 97, k := 73 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec21_21 : FaceRec :=
  { s := 4321,
    a := [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true],
    f := [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 7, cp := 97, j := 2, c := 388, twoK := 8 }, P := 97, k := 17 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 679, cp := 5, j := 1, c := 10, twoK := 8 }, P := 97, k := 70 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 7, cp := 97, j := 2, c := 388, twoK := 8 }, P := 97, k := 91 }], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec21_22 : FaceRec :=
  { s := 4489,
    a := [true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true],
    f := [[], [], [{ f := { a := 291, cp := 5, j := 0, c := 5, twoK := 4 }, P := 97, k := 2 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 15, cp := 97, j := 1, c := 194, twoK := 8 }, P := 97, k := 41 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 7, cp := 97, j := 2, c := 388, twoK := 8 }, P := 97, k := 61 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 7, cp := 97, j := 2, c := 388, twoK := 8 }, P := 97, k := 84 }], [], [], [], [], [], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec21_23 : FaceRec :=
  { s := 5041,
    a := [true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true],
    f := [[], [], [], [], [{ f := { a := 7, cp := 97, j := 1, c := 194, twoK := 8 }, P := 97, k := 4 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 7, cp := 97, j := 1, c := 194, twoK := 8 }, P := 97, k := 27 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 679, cp := 5, j := 0, c := 5, twoK := 4 }, P := 97, k := 42 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 679, cp := 55, j := 1, c := 110, twoK := 8 }, P := 97, k := 64 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec21_24 : FaceRec :=
  { s := 5161,
    a := [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true],
    f := [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 679, cp := 5, j := 1, c := 10, twoK := 8 }, P := 97, k := 17 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 7, cp := 97, j := 2, c := 388, twoK := 8 }, P := 97, k := 38 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 7, cp := 97, j := 2, c := 388, twoK := 8 }, P := 97, k := 61 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 11, cp := 291, j := 0, c := 291, twoK := 4 }, P := 97, k := 88 }], [], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec21_25 : FaceRec :=
  { s := 5329,
    a := [true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true],
    f := [[], [], [], [], [], [], [], [], [{ f := { a := 7, cp := 97, j := 2, c := 388, twoK := 8 }, P := 97, k := 8 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 7, cp := 97, j := 2, c := 388, twoK := 8 }, P := 97, k := 31 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 291, cp := 5, j := 0, c := 5, twoK := 4 }, P := 97, k := 46 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 55, cp := 97, j := 1, c := 194, twoK := 8 }, P := 97, k := 64 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 15, cp := 97, j := 1, c := 194, twoK := 8 }, P := 97, k := 85 }], [], [], [], [], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec21_26 : FaceRec :=
  { s := 5569,
    a := [true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true],
    f := [[], [], [{ f := { a := 7, cp := 97, j := 0, c := 97, twoK := 4 }, P := 97, k := 2 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 291, cp := 5, j := 0, c := 5, twoK := 4 }, P := 97, k := 17 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 15, cp := 97, j := 1, c := 194, twoK := 8 }, P := 97, k := 56 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 7, cp := 97, j := 0, c := 97, twoK := 4 }, P := 97, k := 76 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec21_27 : FaceRec :=
  { s := 6001,
    a := [true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, true, true, true],
    f := [[], [], [], [], [], [], [], [], [{ f := { a := 7, cp := 97, j := 2, c := 388, twoK := 8 }, P := 97, k := 8 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 679, cp := 5, j := 1, c := 10, twoK := 8 }, P := 97, k := 61 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 7, cp := 97, j := 2, c := 388, twoK := 8 }, P := 97, k := 82 }], [], [], [], [], [], [{ f := { a := 291, cp := 11, j := 0, c := 11, twoK := 4 }, P := 97, k := 88 }], [], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec21_28 : FaceRec :=
  { s := 6169,
    a := [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true],
    f := [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 15, cp := 97, j := 1, c := 194, twoK := 8 }, P := 97, k := 32 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 7, cp := 97, j := 2, c := 388, twoK := 8 }, P := 97, k := 52 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 7, cp := 97, j := 2, c := 388, twoK := 8 }, P := 97, k := 75 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 291, cp := 5, j := 0, c := 5, twoK := 4 }, P := 97, k := 90 }], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec21_29 : FaceRec :=
  { s := 6241,
    a := [true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true],
    f := [[], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 679, cp := 5, j := 2, c := 20, twoK := 8 }, P := 97, k := 11 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 1067, cp := 21, j := 0, c := 21, twoK := 4 }, P := 97, k := 38 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 7, cp := 97, j := 0, c := 97, twoK := 4 }, P := 97, k := 53 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 7, cp := 97, j := 0, c := 97, twoK := 4 }, P := 97, k := 76 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec21_30 : FaceRec :=
  { s := 6889,
    a := [true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true],
    f := [[], [], [], [{ f := { a := 291, cp := 5, j := 0, c := 5, twoK := 4 }, P := 97, k := 3 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 15, cp := 97, j := 1, c := 194, twoK := 8 }, P := 97, k := 42 }], [], [], [], [], [], [], [], [], [], [{ f := { a := 1455, cp := 7, j := 1, c := 14, twoK := 8 }, P := 97, k := 52 }], [], [], [], [], [], [], [], [], [], [{ f := { a := 7, cp := 97, j := 1, c := 194, twoK := 8 }, P := 97, k := 62 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 7, cp := 97, j := 1, c := 194, twoK := 8 }, P := 97, k := 85 }], [], [], [], [], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec21_31 : FaceRec :=
  { s := 7561,
    a := [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true],
    f := [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 7, cp := 97, j := 1, c := 194, twoK := 8 }, P := 97, k := 39 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 7, cp := 97, j := 1, c := 194, twoK := 8 }, P := 97, k := 62 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 679, cp := 5, j := 0, c := 5, twoK := 4 }, P := 97, k := 77 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 55, cp := 679, j := 2, c := 2716, twoK := 8 }, P := 97, k := 95 }], []] }

set_option maxRecDepth 400000 in
def rec21_32 : FaceRec :=
  { s := 7681,
    a := [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false],
    f := [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 679, cp := 5, j := 1, c := 10, twoK := 8 }, P := 97, k := 52 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 7, cp := 97, j := 2, c := 388, twoK := 8 }, P := 97, k := 73 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 7, cp := 97, j := 2, c := 388, twoK := 8 }, P := 97, k := 96 }]] }

set_option maxRecDepth 400000 in
def rec21_33 : FaceRec :=
  { s := 7921,
    a := [true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true],
    f := [[], [], [{ f := { a := 679, cp := 5, j := 2, c := 20, twoK := 8 }, P := 97, k := 2 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 7, cp := 97, j := 0, c := 97, twoK := 4 }, P := 97, k := 44 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 7, cp := 97, j := 0, c := 97, twoK := 4 }, P := 97, k := 67 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec21_34 : FaceRec :=
  { s := 8089,
    a := [true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, false],
    f := [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 7, cp := 97, j := 0, c := 97, twoK := 4 }, P := 97, k := 14 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 7, cp := 97, j := 0, c := 97, twoK := 4 }, P := 97, k := 37 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 291, cp := 5, j := 0, c := 5, twoK := 4 }, P := 97, k := 52 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 15, cp := 97, j := 1, c := 194, twoK := 8 }, P := 97, k := 91 }], [], [], [], [], [{ f := { a := 1067, cp := 21, j := 0, c := 21, twoK := 4 }, P := 97, k := 96 }]] }

set_option maxRecDepth 400000 in
def rec21_35 : FaceRec :=
  { s := 8761,
    a := [true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, false, true, true, true, true, true, true, true, true],
    f := [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 7, cp := 97, j := 0, c := 97, twoK := 4 }, P := 97, k := 14 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 679, cp := 5, j := 2, c := 20, twoK := 8 }, P := 97, k := 46 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 1067, cp := 7, j := 0, c := 7, twoK := 4 }, P := 97, k := 83 }], [], [], [], [], [{ f := { a := 7, cp := 97, j := 0, c := 97, twoK := 4 }, P := 97, k := 88 }], [], [], [], [], [], [], [], []] }

/-- The thirty six records of the prime 97. -/
def data21 : List FaceRec :=
  [rec21_0, rec21_1, rec21_2, rec21_3, rec21_4, rec21_5, rec21_6, rec21_7, rec21_8, rec21_9, rec21_10, rec21_11, rec21_12, rec21_13, rec21_14, rec21_15, rec21_16, rec21_17, rec21_18, rec21_19, rec21_20, rec21_21, rec21_22, rec21_23, rec21_24, rec21_25, rec21_26, rec21_27, rec21_28, rec21_29, rec21_30, rec21_31, rec21_32, rec21_33, rec21_34, rec21_35]

/-- The modulus of stage 21: 9240 * 998081369673384599460217379797297. -/
def M21 : Nat := 9240 * 998081369673384599460217379797297

-- Every base class has a record.
set_option maxRecDepth 400000 in
theorem data21_classes : ∀ s ∈ residualClasses, ∃ e ∈ data21, e.s = s := by
  decide

-- Every residue that is not allowed stores a progression with period 97 and
-- offset the residue.
set_option maxRecDepth 400000 in
theorem data21_cells : ∀ e ∈ data21, ∀ t < 97, e.a.getD t false = false →
    ∃ g, g ∈ e.f.getD t ([] : List Nine.Stage4Data.Prog4) ∧ g.P = 97 ∧ g.k = t := by
  decide

-- The facts of every stored face progression.
set_option maxRecDepth 400000 in
theorem data21_facts : ∀ e ∈ data21, ∀ c ∈ e.f, ∀ g ∈ c, FaceFacts 97 e.s g := by
  decide

-- The tables hold 3345 allowed residues and the records store 147
-- face progressions.
set_option maxRecDepth 400000 in
theorem counts21 :
    (data21.flatMap (fun e => e.a)).count true = 3345 ∧
      (data21.flatMap (fun e => e.f.flatMap id)).length = 147 := by
  decide

/-- An integer is undecided after stage 21 when it is undecided after stage
    20 and the residue of its index modulo 97 is allowed. -/
def Residual21 (n : Nat) : Prop :=
  Residual20 n ∧ InFaceTables data21 97 M21 n = true

/-- The cover of stage 21. -/
theorem reduce21 (n : Nat) (hn : 2 ≤ n) (h : ¬ Residual21 n) : Solvable n :=
  face_stage Residual20 reduce20 97 998081369673384599460217379797297 M21 (by decide) (by decide) (by decide) (by decide)
    data21 data21_classes data21_cells data21_facts n hn h

/-- A least counterexample is undecided after stage 21. -/
theorem least21 (n : Nat) (hn : 2 ≤ n) (h : ¬ Solvable n) (_hmin : ∀ m, 2 ≤ m → m < n → Solvable m) :
    Residual21 n :=
  Classical.byContradiction (fun hc => h (reduce21 n hn hc))

#print axioms data21_classes
#print axioms data21_cells
#print axioms data21_facts
#print axioms counts21
#print axioms reduce21
#print axioms least21

end Nine.Stage21
