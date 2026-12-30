import Proofs.Stage18

/- Stage 19: the prime 83 by faces (Proofs/Faces.lean).

   The records store 265 face progressions and the tables hold 2723
   allowed residues modulo 83. An integer is undecided after stage 19 when it
   is undecided after stage 18 and the residue of its index modulo 83 is
   allowed for its base class. Every integer at least two that is not undecided
   after stage 19 is solvable, and a least counterexample is undecided after
   stage 19. Every statement is unconditional. -/
namespace Nine.Stage19
open Nine.Fractions Nine.Straus Nine.Cover Nine.Faces Nine.Stage4Data Nine.Stage18

-- The thirty six records of the prime 83.
set_option maxRecDepth 400000 in
def rec19_0 : FaceRec :=
  { s := 1,
    a := [true, true, false, false, true, true, false, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true],
    f := [[], [], [{ f := { a := 83, cp := 7, j := 0, c := 7, twoK := 4 }, P := 83, k := 2 }], [{ f := { a := 83, cp := 21, j := 0, c := 21, twoK := 4 }, P := 83, k := 3 }], [], [], [{ f := { a := 3, cp := 83, j := 0, c := 83, twoK := 4 }, P := 83, k := 6 }], [], [], [], [], [], [{ f := { a := 7, cp := 83, j := 1, c := 166, twoK := 8 }, P := 83, k := 12 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 83, j := 0, c := 83, twoK := 4 }, P := 83, k := 43 }], [], [], [], [], [], [{ f := { a := 83, cp := 1, j := 0, c := 1, twoK := 4 }, P := 83, k := 49 }], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 83, cp := 3, j := 0, c := 3, twoK := 4 }, P := 83, k := 61 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec19_1 : FaceRec :=
  { s := 169,
    a := [true, true, true, true, true, false, false, true, true, false, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true],
    f := [[], [], [], [], [], [{ f := { a := 83, cp := 7, j := 0, c := 7, twoK := 4 }, P := 83, k := 5 }], [{ f := { a := 83, cp := 21, j := 0, c := 21, twoK := 4 }, P := 83, k := 6 }], [], [], [{ f := { a := 3, cp := 83, j := 0, c := 83, twoK := 4 }, P := 83, k := 9 }], [], [], [], [], [], [{ f := { a := 7, cp := 83, j := 1, c := 166, twoK := 8 }, P := 83, k := 15 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 83, j := 0, c := 83, twoK := 4 }, P := 83, k := 46 }], [], [], [], [], [], [{ f := { a := 83, cp := 1, j := 0, c := 1, twoK := 4 }, P := 83, k := 52 }], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 83, cp := 3, j := 0, c := 3, twoK := 4 }, P := 83, k := 64 }], [], [], [], [], [], [{ f := { a := 415, cp := 1, j := 2, c := 4, twoK := 8 }, P := 83, k := 70 }], [], [], [], [], [], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec19_2 : FaceRec :=
  { s := 289,
    a := [true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, false, true, true, true, false, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, true, true, true, false, true, true, false, true, true, true, true],
    f := [[], [{ f := { a := 415, cp := 1, j := 2, c := 4, twoK := 8 }, P := 83, k := 1 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 83, j := 0, c := 83, twoK := 4 }, P := 83, k := 23 }], [], [], [], [], [], [{ f := { a := 7, cp := 83, j := 2, c := 332, twoK := 8 }, P := 83, k := 29 }], [], [], [], [{ f := { a := 231, cp := 83, j := 2, c := 332, twoK := 8 }, P := 83, k := 33 }], [], [{ f := { a := 11, cp := 1245, j := 0, c := 1245, twoK := 4 }, P := 83, k := 35 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 83, j := 0, c := 83, twoK := 4 }, P := 83, k := 60 }], [], [], [], [], [], [{ f := { a := 83, cp := 1, j := 0, c := 1, twoK := 4 }, P := 83, k := 66 }], [], [], [], [], [], [], [], [], [{ f := { a := 415, cp := 11, j := 2, c := 44, twoK := 8 }, P := 83, k := 75 }], [], [], [{ f := { a := 83, cp := 3, j := 0, c := 3, twoK := 4 }, P := 83, k := 78 }], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec19_3 : FaceRec :=
  { s := 361,
    a := [true, true, false, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, false, true, true, true, false, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true],
    f := [[], [], [{ f := { a := 3, cp := 83, j := 0, c := 83, twoK := 4 }, P := 83, k := 2 }], [], [], [], [], [], [{ f := { a := 83, cp := 1, j := 0, c := 1, twoK := 4 }, P := 83, k := 8 }], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 83, cp := 3, j := 0, c := 3, twoK := 4 }, P := 83, k := 20 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 83, j := 0, c := 83, twoK := 4 }, P := 83, k := 48 }], [], [], [], [], [], [{ f := { a := 7, cp := 83, j := 0, c := 83, twoK := 4 }, P := 83, k := 54 }], [], [], [], [{ f := { a := 231, cp := 83, j := 0, c := 83, twoK := 4 }, P := 83, k := 58 }], [], [{ f := { a := 11, cp := 83, j := 0, c := 83, twoK := 4 }, P := 83, k := 60 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec19_4 : FaceRec :=
  { s := 529,
    a := [true, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true],
    f := [[], [], [], [], [], [{ f := { a := 3, cp := 83, j := 0, c := 83, twoK := 4 }, P := 83, k := 5 }], [], [], [], [], [], [{ f := { a := 83, cp := 1, j := 0, c := 1, twoK := 4 }, P := 83, k := 11 }], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 83, cp := 3, j := 0, c := 3, twoK := 4 }, P := 83, k := 23 }], [], [], [], [], [], [{ f := { a := 415, cp := 1, j := 2, c := 4, twoK := 8 }, P := 83, k := 29 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 83, j := 0, c := 83, twoK := 4 }, P := 83, k := 51 }], [], [], [], [], [], [{ f := { a := 7, cp := 83, j := 0, c := 83, twoK := 4 }, P := 83, k := 57 }], [], [], [], [], [], [{ f := { a := 11, cp := 415, j := 0, c := 415, twoK := 4 }, P := 83, k := 63 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec19_5 : FaceRec :=
  { s := 841,
    a := [true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, false, false, true, true, false, false, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true],
    f := [[], [], [], [], [], [], [], [{ f := { a := 83, cp := 33, j := 0, c := 33, twoK := 4 }, P := 83, k := 7 }], [], [], [], [], [], [], [], [], [], [{ f := { a := 83, cp := 7, j := 0, c := 7, twoK := 4 }, P := 83, k := 17 }], [{ f := { a := 83, cp := 21, j := 0, c := 21, twoK := 4 }, P := 83, k := 18 }], [], [], [{ f := { a := 3, cp := 83, j := 0, c := 83, twoK := 4 }, P := 83, k := 21 }], [{ f := { a := 83, cp := 77, j := 0, c := 77, twoK := 4 }, P := 83, k := 22 }], [], [], [], [], [{ f := { a := 7, cp := 83, j := 1, c := 166, twoK := 8 }, P := 83, k := 27 }], [], [], [], [], [], [{ f := { a := 11, cp := 249, j := 0, c := 249, twoK := 4 }, P := 83, k := 33 }], [], [], [], [], [], [], [], [{ f := { a := 83, cp := 11, j := 0, c := 11, twoK := 4 }, P := 83, k := 41 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 83, j := 0, c := 83, twoK := 4 }, P := 83, k := 58 }], [], [], [], [], [], [{ f := { a := 83, cp := 1, j := 0, c := 1, twoK := 4 }, P := 83, k := 64 }], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 83, cp := 3, j := 0, c := 3, twoK := 4 }, P := 83, k := 76 }], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec19_6 : FaceRec :=
  { s := 961,
    a := [true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true],
    f := [[], [], [], [], [], [], [], [{ f := { a := 83, cp := 3, j := 0, c := 3, twoK := 4 }, P := 83, k := 7 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 83, j := 0, c := 83, twoK := 4 }, P := 83, k := 35 }], [], [], [], [], [], [{ f := { a := 7, cp := 83, j := 2, c := 332, twoK := 8 }, P := 83, k := 41 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 83, j := 0, c := 83, twoK := 4 }, P := 83, k := 72 }], [], [], [], [], [], [{ f := { a := 83, cp := 1, j := 0, c := 1, twoK := 4 }, P := 83, k := 78 }], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec19_7 : FaceRec :=
  { s := 1201,
    a := [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true],
    f := [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 83, j := 0, c := 83, twoK := 4 }, P := 83, k := 17 }], [], [], [], [], [], [{ f := { a := 83, cp := 1, j := 0, c := 1, twoK := 4 }, P := 83, k := 23 }], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 83, cp := 3, j := 0, c := 3, twoK := 4 }, P := 83, k := 35 }], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 2739, cp := 5, j := 0, c := 5, twoK := 4 }, P := 83, k := 47 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 83, j := 0, c := 83, twoK := 4 }, P := 83, k := 63 }], [], [], [], [], [], [{ f := { a := 7, cp := 83, j := 0, c := 83, twoK := 4 }, P := 83, k := 69 }], [], [], [], [], [], [], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec19_8 : FaceRec :=
  { s := 1369,
    a := [true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true],
    f := [[], [], [], [{ f := { a := 83, cp := 11, j := 0, c := 11, twoK := 4 }, P := 83, k := 3 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 83, j := 0, c := 83, twoK := 4 }, P := 83, k := 20 }], [], [], [], [], [], [{ f := { a := 83, cp := 1, j := 0, c := 1, twoK := 4 }, P := 83, k := 26 }], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 83, cp := 3, j := 0, c := 3, twoK := 4 }, P := 83, k := 38 }], [], [], [], [], [], [{ f := { a := 415, cp := 1, j := 2, c := 4, twoK := 8 }, P := 83, k := 44 }], [], [], [], [], [], [], [], [{ f := { a := 83, cp := 33, j := 0, c := 33, twoK := 4 }, P := 83, k := 52 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 83, j := 0, c := 83, twoK := 4 }, P := 83, k := 66 }], [], [], [], [], [], [{ f := { a := 7, cp := 83, j := 0, c := 83, twoK := 4 }, P := 83, k := 72 }], [], [], [], [], [], [{ f := { a := 11, cp := 249, j := 0, c := 249, twoK := 4 }, P := 83, k := 78 }], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec19_9 : FaceRec :=
  { s := 1681,
    a := [true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, false, true, true, false, true, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, false, true, true, true],
    f := [[], [], [], [], [], [], [], [], [{ f := { a := 83, cp := 3, j := 0, c := 3, twoK := 4 }, P := 83, k := 8 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 83, cp := 7, j := 0, c := 7, twoK := 4 }, P := 83, k := 32 }], [{ f := { a := 83, cp := 21, j := 0, c := 21, twoK := 4 }, P := 83, k := 33 }], [], [], [{ f := { a := 3, cp := 83, j := 0, c := 83, twoK := 4 }, P := 83, k := 36 }], [], [], [], [], [], [{ f := { a := 7, cp := 83, j := 1, c := 166, twoK := 8 }, P := 83, k := 42 }], [], [], [], [], [], [{ f := { a := 11, cp := 83, j := 0, c := 83, twoK := 4 }, P := 83, k := 48 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 83, j := 0, c := 83, twoK := 4 }, P := 83, k := 73 }], [], [], [], [], [], [{ f := { a := 83, cp := 1, j := 0, c := 1, twoK := 4 }, P := 83, k := 79 }], [], [], []] }

set_option maxRecDepth 400000 in
def rec19_10 : FaceRec :=
  { s := 1849,
    a := [true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, false, true, true, false, true, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, false],
    f := [[], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 83, cp := 3, j := 0, c := 3, twoK := 4 }, P := 83, k := 11 }], [], [], [], [], [], [{ f := { a := 415, cp := 1, j := 2, c := 4, twoK := 8 }, P := 83, k := 17 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 83, cp := 7, j := 0, c := 7, twoK := 4 }, P := 83, k := 35 }], [{ f := { a := 83, cp := 21, j := 0, c := 21, twoK := 4 }, P := 83, k := 36 }], [], [], [{ f := { a := 3, cp := 83, j := 0, c := 83, twoK := 4 }, P := 83, k := 39 }], [], [], [], [], [], [{ f := { a := 7, cp := 83, j := 1, c := 166, twoK := 8 }, P := 83, k := 45 }], [], [], [], [], [], [{ f := { a := 11, cp := 415, j := 0, c := 415, twoK := 4 }, P := 83, k := 51 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 83, j := 0, c := 83, twoK := 4 }, P := 83, k := 76 }], [], [], [], [], [], [{ f := { a := 83, cp := 1, j := 0, c := 1, twoK := 4 }, P := 83, k := 82 }]] }

set_option maxRecDepth 400000 in
def rec19_11 : FaceRec :=
  { s := 2041,
    a := [true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true],
    f := [[], [{ f := { a := 7, cp := 83, j := 0, c := 83, twoK := 4 }, P := 83, k := 1 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 83, j := 0, c := 83, twoK := 4 }, P := 83, k := 32 }], [], [], [], [], [], [{ f := { a := 83, cp := 1, j := 0, c := 1, twoK := 4 }, P := 83, k := 38 }], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 83, cp := 3, j := 0, c := 3, twoK := 4 }, P := 83, k := 50 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 83, j := 0, c := 83, twoK := 4 }, P := 83, k := 78 }], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec19_12 : FaceRec :=
  { s := 2209,
    a := [true, true, true, true, false, true, true, true, false, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true],
    f := [[], [], [], [], [{ f := { a := 7, cp := 83, j := 0, c := 83, twoK := 4 }, P := 83, k := 4 }], [], [], [], [{ f := { a := 231, cp := 83, j := 0, c := 83, twoK := 4 }, P := 83, k := 8 }], [], [{ f := { a := 11, cp := 83, j := 0, c := 83, twoK := 4 }, P := 83, k := 10 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 83, j := 0, c := 83, twoK := 4 }, P := 83, k := 35 }], [], [], [], [], [], [{ f := { a := 83, cp := 1, j := 0, c := 1, twoK := 4 }, P := 83, k := 41 }], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 83, cp := 3, j := 0, c := 3, twoK := 4 }, P := 83, k := 53 }], [], [], [], [], [], [{ f := { a := 415, cp := 1, j := 2, c := 4, twoK := 8 }, P := 83, k := 59 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 83, j := 0, c := 83, twoK := 4 }, P := 83, k := 81 }], []] }

set_option maxRecDepth 400000 in
def rec19_13 : FaceRec :=
  { s := 2521,
    a := [true, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, false, false, true, true, false, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true],
    f := [[], [], [], [], [], [{ f := { a := 3, cp := 83, j := 0, c := 83, twoK := 4 }, P := 83, k := 5 }], [], [], [], [], [], [{ f := { a := 83, cp := 1, j := 0, c := 1, twoK := 4 }, P := 83, k := 11 }], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 83, cp := 3, j := 0, c := 3, twoK := 4 }, P := 83, k := 23 }], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 2739, cp := 5, j := 0, c := 5, twoK := 4 }, P := 83, k := 35 }], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 83, cp := 7, j := 0, c := 7, twoK := 4 }, P := 83, k := 47 }], [{ f := { a := 83, cp := 21, j := 0, c := 21, twoK := 4 }, P := 83, k := 48 }], [], [], [{ f := { a := 3, cp := 83, j := 0, c := 83, twoK := 4 }, P := 83, k := 51 }], [], [], [], [], [], [{ f := { a := 7, cp := 83, j := 1, c := 166, twoK := 8 }, P := 83, k := 57 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec19_14 : FaceRec :=
  { s := 2641,
    a := [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true],
    f := [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 83, j := 0, c := 83, twoK := 4 }, P := 83, k := 19 }], [], [], [], [], [], [{ f := { a := 83, cp := 1, j := 0, c := 1, twoK := 4 }, P := 83, k := 25 }], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 83, cp := 3, j := 0, c := 3, twoK := 4 }, P := 83, k := 37 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 83, j := 0, c := 83, twoK := 4 }, P := 83, k := 65 }], [], [], [], [], [], [{ f := { a := 7, cp := 83, j := 2, c := 332, twoK := 8 }, P := 83, k := 71 }], [], [], [], [], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec19_15 : FaceRec :=
  { s := 2689,
    a := [true, true, true, true, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, false, false, true, true, false, false, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true],
    f := [[], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 83, j := 0, c := 83, twoK := 4 }, P := 83, k := 8 }], [], [], [], [], [], [{ f := { a := 83, cp := 1, j := 0, c := 1, twoK := 4 }, P := 83, k := 14 }], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 83, cp := 3, j := 0, c := 3, twoK := 4 }, P := 83, k := 26 }], [], [], [], [], [], [{ f := { a := 415, cp := 1, j := 2, c := 4, twoK := 8 }, P := 83, k := 32 }], [], [], [], [], [], [], [], [{ f := { a := 83, cp := 33, j := 0, c := 33, twoK := 4 }, P := 83, k := 40 }], [], [], [], [], [], [], [], [], [], [{ f := { a := 83, cp := 7, j := 0, c := 7, twoK := 4 }, P := 83, k := 50 }], [{ f := { a := 83, cp := 21, j := 0, c := 21, twoK := 4 }, P := 83, k := 51 }], [], [], [{ f := { a := 3, cp := 83, j := 0, c := 83, twoK := 4 }, P := 83, k := 54 }], [{ f := { a := 83, cp := 77, j := 0, c := 77, twoK := 4 }, P := 83, k := 55 }], [], [], [], [], [{ f := { a := 7, cp := 83, j := 1, c := 166, twoK := 8 }, P := 83, k := 60 }], [], [], [], [], [], [{ f := { a := 11, cp := 249, j := 0, c := 249, twoK := 4 }, P := 83, k := 66 }], [], [], [], [], [], [], [], [{ f := { a := 83, cp := 11, j := 0, c := 11, twoK := 4 }, P := 83, k := 74 }], [], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec19_16 : FaceRec :=
  { s := 2809,
    a := [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, true, true, false],
    f := [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 83, j := 0, c := 83, twoK := 4 }, P := 83, k := 22 }], [], [], [], [], [], [{ f := { a := 83, cp := 1, j := 0, c := 1, twoK := 4 }, P := 83, k := 28 }], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 83, cp := 3, j := 0, c := 3, twoK := 4 }, P := 83, k := 40 }], [], [], [], [], [], [{ f := { a := 415, cp := 1, j := 2, c := 4, twoK := 8 }, P := 83, k := 46 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 83, j := 0, c := 83, twoK := 4 }, P := 83, k := 68 }], [], [], [], [], [], [{ f := { a := 7, cp := 83, j := 2, c := 332, twoK := 8 }, P := 83, k := 74 }], [], [], [], [], [], [], [], [{ f := { a := 6391, cp := 5, j := 1, c := 10, twoK := 8 }, P := 83, k := 82 }]] }

set_option maxRecDepth 400000 in
def rec19_17 : FaceRec :=
  { s := 3361,
    a := [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, false, true, true, false, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true],
    f := [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 83, j := 0, c := 83, twoK := 4 }, P := 83, k := 20 }], [], [], [], [], [], [{ f := { a := 83, cp := 1, j := 0, c := 1, twoK := 4 }, P := 83, k := 26 }], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 83, cp := 3, j := 0, c := 3, twoK := 4 }, P := 83, k := 38 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 83, cp := 7, j := 0, c := 7, twoK := 4 }, P := 83, k := 62 }], [{ f := { a := 83, cp := 21, j := 0, c := 21, twoK := 4 }, P := 83, k := 63 }], [], [], [{ f := { a := 3, cp := 83, j := 0, c := 83, twoK := 4 }, P := 83, k := 66 }], [], [], [], [], [], [{ f := { a := 7, cp := 83, j := 1, c := 166, twoK := 8 }, P := 83, k := 72 }], [], [], [], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec19_18 : FaceRec :=
  { s := 3481,
    a := [true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true],
    f := [[], [], [], [{ f := { a := 7, cp := 83, j := 2, c := 332, twoK := 8 }, P := 83, k := 3 }], [], [], [], [], [], [{ f := { a := 11, cp := 249, j := 0, c := 249, twoK := 4 }, P := 83, k := 9 }], [], [], [], [], [], [], [], [{ f := { a := 83, cp := 11, j := 0, c := 11, twoK := 4 }, P := 83, k := 17 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 83, j := 0, c := 83, twoK := 4 }, P := 83, k := 34 }], [], [], [], [], [], [{ f := { a := 83, cp := 1, j := 0, c := 1, twoK := 4 }, P := 83, k := 40 }], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 83, cp := 3, j := 0, c := 3, twoK := 4 }, P := 83, k := 52 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 83, cp := 33, j := 0, c := 33, twoK := 4 }, P := 83, k := 66 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 83, j := 0, c := 83, twoK := 4 }, P := 83, k := 80 }], [], []] }

set_option maxRecDepth 400000 in
def rec19_19 : FaceRec :=
  { s := 3529,
    a := [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, false, true, true, false, true, true, true, true, true, false, true, true, true, true, true, false, true],
    f := [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 83, j := 0, c := 83, twoK := 4 }, P := 83, k := 23 }], [], [], [], [], [], [{ f := { a := 83, cp := 1, j := 0, c := 1, twoK := 4 }, P := 83, k := 29 }], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 83, cp := 3, j := 0, c := 3, twoK := 4 }, P := 83, k := 41 }], [], [], [], [], [], [{ f := { a := 415, cp := 1, j := 2, c := 4, twoK := 8 }, P := 83, k := 47 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 83, cp := 7, j := 0, c := 7, twoK := 4 }, P := 83, k := 65 }], [{ f := { a := 83, cp := 21, j := 0, c := 21, twoK := 4 }, P := 83, k := 66 }], [], [], [{ f := { a := 3, cp := 83, j := 0, c := 83, twoK := 4 }, P := 83, k := 69 }], [], [], [], [], [], [{ f := { a := 7, cp := 83, j := 1, c := 166, twoK := 8 }, P := 83, k := 75 }], [], [], [], [], [], [{ f := { a := 11, cp := 83, j := 0, c := 83, twoK := 4 }, P := 83, k := 81 }], []] }

set_option maxRecDepth 400000 in
def rec19_20 : FaceRec :=
  { s := 3721,
    a := [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, false, true, true],
    f := [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 83, j := 0, c := 83, twoK := 4 }, P := 83, k := 25 }], [], [], [], [], [], [{ f := { a := 7, cp := 83, j := 0, c := 83, twoK := 4 }, P := 83, k := 31 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 415, cp := 11, j := 0, c := 11, twoK := 4 }, P := 83, k := 45 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 83, j := 0, c := 83, twoK := 4 }, P := 83, k := 62 }], [], [], [], [], [], [{ f := { a := 83, cp := 1, j := 0, c := 1, twoK := 4 }, P := 83, k := 68 }], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 83, cp := 3, j := 0, c := 3, twoK := 4 }, P := 83, k := 80 }], [], []] }

set_option maxRecDepth 400000 in
def rec19_21 : FaceRec :=
  { s := 4321,
    a := [true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true],
    f := [[], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 83, j := 0, c := 83, twoK := 4 }, P := 83, k := 12 }], [], [], [], [], [], [{ f := { a := 7, cp := 83, j := 2, c := 332, twoK := 8 }, P := 83, k := 18 }], [], [], [], [], [], [{ f := { a := 11, cp := 83, j := 0, c := 83, twoK := 4 }, P := 83, k := 24 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 83, j := 0, c := 83, twoK := 4 }, P := 83, k := 49 }], [], [], [], [], [], [{ f := { a := 83, cp := 1, j := 0, c := 1, twoK := 4 }, P := 83, k := 55 }], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 83, cp := 3, j := 0, c := 3, twoK := 4 }, P := 83, k := 67 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec19_22 : FaceRec :=
  { s := 4489,
    a := [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, true],
    f := [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 83, j := 0, c := 83, twoK := 4 }, P := 83, k := 15 }], [], [], [], [], [], [{ f := { a := 7, cp := 83, j := 2, c := 332, twoK := 8 }, P := 83, k := 21 }], [], [], [], [], [], [{ f := { a := 11, cp := 415, j := 0, c := 415, twoK := 4 }, P := 83, k := 27 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 83, j := 0, c := 83, twoK := 4 }, P := 83, k := 52 }], [], [], [], [], [], [{ f := { a := 83, cp := 1, j := 0, c := 1, twoK := 4 }, P := 83, k := 58 }], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 83, cp := 3, j := 0, c := 3, twoK := 4 }, P := 83, k := 70 }], [], [], [], [], [], [{ f := { a := 415, cp := 1, j := 2, c := 4, twoK := 8 }, P := 83, k := 76 }], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec19_23 : FaceRec :=
  { s := 5041,
    a := [true, true, true, true, true, true, true, true, true, false, false, true, true, false, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true],
    f := [[], [], [], [], [], [], [], [], [], [{ f := { a := 83, cp := 7, j := 0, c := 7, twoK := 4 }, P := 83, k := 9 }], [{ f := { a := 83, cp := 21, j := 0, c := 21, twoK := 4 }, P := 83, k := 10 }], [], [], [{ f := { a := 3, cp := 83, j := 0, c := 83, twoK := 4 }, P := 83, k := 13 }], [], [], [], [], [], [{ f := { a := 7, cp := 83, j := 1, c := 166, twoK := 8 }, P := 83, k := 19 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 415, cp := 11, j := 0, c := 11, twoK := 4 }, P := 83, k := 33 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 83, j := 0, c := 83, twoK := 4 }, P := 83, k := 50 }], [], [], [], [], [], [{ f := { a := 83, cp := 1, j := 0, c := 1, twoK := 4 }, P := 83, k := 56 }], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 83, cp := 3, j := 0, c := 3, twoK := 4 }, P := 83, k := 68 }], [], [], [], [], [], [], [], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec19_24 : FaceRec :=
  { s := 5161,
    a := [true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, false],
    f := [[], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 2739, cp := 5, j := 0, c := 5, twoK := 4 }, P := 83, k := 11 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 83, j := 0, c := 83, twoK := 4 }, P := 83, k := 27 }], [], [], [], [], [], [{ f := { a := 7, cp := 83, j := 2, c := 332, twoK := 8 }, P := 83, k := 33 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 83, j := 0, c := 83, twoK := 4 }, P := 83, k := 64 }], [], [], [], [], [], [{ f := { a := 83, cp := 1, j := 0, c := 1, twoK := 4 }, P := 83, k := 70 }], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 83, cp := 3, j := 0, c := 3, twoK := 4 }, P := 83, k := 82 }]] }

set_option maxRecDepth 400000 in
def rec19_25 : FaceRec :=
  { s := 5329,
    a := [true, true, false, true, true, true, true, true, false, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true],
    f := [[], [], [{ f := { a := 83, cp := 3, j := 0, c := 3, twoK := 4 }, P := 83, k := 2 }], [], [], [], [], [], [{ f := { a := 415, cp := 1, j := 2, c := 4, twoK := 8 }, P := 83, k := 8 }], [], [], [], [], [], [], [], [{ f := { a := 83, cp := 33, j := 0, c := 33, twoK := 4 }, P := 83, k := 16 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 83, j := 0, c := 83, twoK := 4 }, P := 83, k := 30 }], [], [], [], [], [], [{ f := { a := 7, cp := 83, j := 2, c := 332, twoK := 8 }, P := 83, k := 36 }], [], [], [], [], [], [{ f := { a := 11, cp := 249, j := 0, c := 249, twoK := 4 }, P := 83, k := 42 }], [], [], [], [], [], [], [], [{ f := { a := 83, cp := 11, j := 0, c := 11, twoK := 4 }, P := 83, k := 50 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 83, j := 0, c := 83, twoK := 4 }, P := 83, k := 67 }], [], [], [], [], [], [{ f := { a := 83, cp := 1, j := 0, c := 1, twoK := 4 }, P := 83, k := 73 }], [], [], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec19_26 : FaceRec :=
  { s := 5569,
    a := [true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, true, true, true, false, true, true, false, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true],
    f := [[], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 83, j := 0, c := 83, twoK := 4 }, P := 83, k := 12 }], [], [], [], [], [], [{ f := { a := 83, cp := 1, j := 0, c := 1, twoK := 4 }, P := 83, k := 18 }], [], [], [], [], [], [], [], [], [{ f := { a := 415, cp := 11, j := 2, c := 44, twoK := 8 }, P := 83, k := 27 }], [], [], [{ f := { a := 83, cp := 3, j := 0, c := 3, twoK := 4 }, P := 83, k := 30 }], [], [], [], [], [], [{ f := { a := 415, cp := 1, j := 2, c := 4, twoK := 8 }, P := 83, k := 36 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 83, j := 0, c := 83, twoK := 4 }, P := 83, k := 58 }], [], [], [], [], [], [{ f := { a := 7, cp := 83, j := 0, c := 83, twoK := 4 }, P := 83, k := 64 }], [], [], [], [], [], [{ f := { a := 11, cp := 1245, j := 0, c := 1245, twoK := 4 }, P := 83, k := 70 }], [], [], [], [], [], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec19_27 : FaceRec :=
  { s := 6001,
    a := [true, true, false, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true],
    f := [[], [], [{ f := { a := 83, cp := 1, j := 0, c := 1, twoK := 4 }, P := 83, k := 2 }], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 83, cp := 3, j := 0, c := 3, twoK := 4 }, P := 83, k := 14 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 83, j := 0, c := 83, twoK := 4 }, P := 83, k := 42 }], [], [], [], [], [], [{ f := { a := 7, cp := 83, j := 2, c := 332, twoK := 8 }, P := 83, k := 48 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 83, j := 0, c := 83, twoK := 4 }, P := 83, k := 79 }], [], [], []] }

set_option maxRecDepth 400000 in
def rec19_28 : FaceRec :=
  { s := 6169,
    a := [true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false],
    f := [[], [], [], [], [], [{ f := { a := 83, cp := 1, j := 0, c := 1, twoK := 4 }, P := 83, k := 5 }], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 83, cp := 3, j := 0, c := 3, twoK := 4 }, P := 83, k := 17 }], [], [], [], [], [], [{ f := { a := 415, cp := 1, j := 2, c := 4, twoK := 8 }, P := 83, k := 23 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 83, j := 0, c := 83, twoK := 4 }, P := 83, k := 45 }], [], [], [], [], [], [{ f := { a := 7, cp := 83, j := 2, c := 332, twoK := 8 }, P := 83, k := 51 }], [], [], [], [], [], [{ f := { a := 11, cp := 83, j := 0, c := 83, twoK := 4 }, P := 83, k := 57 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 83, j := 0, c := 83, twoK := 4 }, P := 83, k := 82 }]] }

set_option maxRecDepth 400000 in
def rec19_29 : FaceRec :=
  { s := 6241,
    a := [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, true],
    f := [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 83, j := 0, c := 83, twoK := 4 }, P := 83, k := 24 }], [], [], [], [], [], [{ f := { a := 83, cp := 1, j := 0, c := 1, twoK := 4 }, P := 83, k := 30 }], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 83, cp := 3, j := 0, c := 3, twoK := 4 }, P := 83, k := 42 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 83, j := 0, c := 83, twoK := 4 }, P := 83, k := 70 }], [], [], [], [], [], [{ f := { a := 7, cp := 83, j := 0, c := 83, twoK := 4 }, P := 83, k := 76 }], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec19_30 : FaceRec :=
  { s := 6889,
    a := [false, true, true, true, true, true, false, true, true, true, true, true, true, true, true, false, true, true, false, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, false, true, true, false, true, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true],
    f := [[{ f := { a := 3, cp := 83, j := 0, c := 83, twoK := 4 }, P := 83, k := 0 }], [], [], [], [], [], [{ f := { a := 83, cp := 1, j := 0, c := 1, twoK := 4 }, P := 83, k := 6 }], [], [], [], [], [], [], [], [], [{ f := { a := 415, cp := 11, j := 2, c := 44, twoK := 8 }, P := 83, k := 15 }], [], [], [{ f := { a := 83, cp := 3, j := 0, c := 3, twoK := 4 }, P := 83, k := 18 }], [], [], [], [], [], [{ f := { a := 415, cp := 1, j := 2, c := 4, twoK := 8 }, P := 83, k := 24 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 83, cp := 7, j := 0, c := 7, twoK := 4 }, P := 83, k := 42 }], [{ f := { a := 83, cp := 21, j := 0, c := 21, twoK := 4 }, P := 83, k := 43 }], [], [], [{ f := { a := 3, cp := 83, j := 0, c := 83, twoK := 4 }, P := 83, k := 46 }], [], [], [], [], [], [{ f := { a := 7, cp := 83, j := 1, c := 166, twoK := 8 }, P := 83, k := 52 }], [], [], [], [], [], [{ f := { a := 11, cp := 1245, j := 0, c := 1245, twoK := 4 }, P := 83, k := 58 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec19_31 : FaceRec :=
  { s := 7561,
    a := [true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, false, true, true, false, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true],
    f := [[], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 83, j := 0, c := 83, twoK := 4 }, P := 83, k := 12 }], [], [], [], [], [], [{ f := { a := 83, cp := 1, j := 0, c := 1, twoK := 4 }, P := 83, k := 18 }], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 83, cp := 3, j := 0, c := 3, twoK := 4 }, P := 83, k := 30 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 83, cp := 7, j := 0, c := 7, twoK := 4 }, P := 83, k := 54 }], [{ f := { a := 83, cp := 21, j := 0, c := 21, twoK := 4 }, P := 83, k := 55 }], [], [], [{ f := { a := 3, cp := 83, j := 0, c := 83, twoK := 4 }, P := 83, k := 58 }], [], [], [], [], [], [{ f := { a := 7, cp := 83, j := 1, c := 166, twoK := 8 }, P := 83, k := 64 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec19_32 : FaceRec :=
  { s := 7681,
    a := [true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, false, true, true, true, false],
    f := [[], [], [], [], [], [], [], [], [], [{ f := { a := 415, cp := 11, j := 0, c := 11, twoK := 4 }, P := 83, k := 9 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 83, j := 0, c := 83, twoK := 4 }, P := 83, k := 26 }], [], [], [], [], [], [{ f := { a := 83, cp := 1, j := 0, c := 1, twoK := 4 }, P := 83, k := 32 }], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 83, cp := 3, j := 0, c := 3, twoK := 4 }, P := 83, k := 44 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 83, j := 0, c := 83, twoK := 4 }, P := 83, k := 72 }], [], [], [], [], [], [{ f := { a := 7, cp := 83, j := 2, c := 332, twoK := 8 }, P := 83, k := 78 }], [], [], [], [{ f := { a := 231, cp := 83, j := 2, c := 332, twoK := 8 }, P := 83, k := 82 }]] }

set_option maxRecDepth 400000 in
def rec19_33 : FaceRec :=
  { s := 7921,
    a := [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true],
    f := [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 83, j := 0, c := 83, twoK := 4 }, P := 83, k := 17 }], [], [], [], [], [], [{ f := { a := 7, cp := 83, j := 0, c := 83, twoK := 4 }, P := 83, k := 23 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 83, j := 0, c := 83, twoK := 4 }, P := 83, k := 54 }], [], [], [], [], [], [{ f := { a := 83, cp := 1, j := 0, c := 1, twoK := 4 }, P := 83, k := 60 }], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 83, cp := 3, j := 0, c := 3, twoK := 4 }, P := 83, k := 72 }], [], [], [], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec19_34 : FaceRec :=
  { s := 8089,
    a := [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, false, true],
    f := [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 83, j := 0, c := 83, twoK := 4 }, P := 83, k := 20 }], [], [], [], [], [], [{ f := { a := 7, cp := 83, j := 0, c := 83, twoK := 4 }, P := 83, k := 26 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 83, j := 0, c := 83, twoK := 4 }, P := 83, k := 57 }], [], [], [], [], [], [{ f := { a := 83, cp := 1, j := 0, c := 1, twoK := 4 }, P := 83, k := 63 }], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 83, cp := 3, j := 0, c := 3, twoK := 4 }, P := 83, k := 75 }], [], [], [], [], [], [{ f := { a := 415, cp := 1, j := 2, c := 4, twoK := 8 }, P := 83, k := 81 }], []] }

set_option maxRecDepth 400000 in
def rec19_35 : FaceRec :=
  { s := 8761,
    a := [true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, true, true],
    f := [[], [], [], [], [{ f := { a := 83, cp := 3, j := 0, c := 3, twoK := 4 }, P := 83, k := 4 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 83, cp := 33, j := 0, c := 33, twoK := 4 }, P := 83, k := 18 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 83, j := 0, c := 83, twoK := 4 }, P := 83, k := 32 }], [], [], [], [], [], [{ f := { a := 7, cp := 83, j := 0, c := 83, twoK := 4 }, P := 83, k := 38 }], [], [], [], [], [], [{ f := { a := 11, cp := 249, j := 0, c := 249, twoK := 4 }, P := 83, k := 44 }], [], [], [], [], [], [], [], [{ f := { a := 83, cp := 11, j := 0, c := 11, twoK := 4 }, P := 83, k := 52 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 3, cp := 83, j := 0, c := 83, twoK := 4 }, P := 83, k := 69 }], [], [], [], [], [], [{ f := { a := 83, cp := 1, j := 0, c := 1, twoK := 4 }, P := 83, k := 75 }], [], [], [], [], [], [], []] }

/-- The thirty six records of the prime 83. -/
def data19 : List FaceRec :=
  [rec19_0, rec19_1, rec19_2, rec19_3, rec19_4, rec19_5, rec19_6, rec19_7, rec19_8, rec19_9, rec19_10, rec19_11, rec19_12, rec19_13, rec19_14, rec19_15, rec19_16, rec19_17, rec19_18, rec19_19, rec19_20, rec19_21, rec19_22, rec19_23, rec19_24, rec19_25, rec19_26, rec19_27, rec19_28, rec19_29, rec19_30, rec19_31, rec19_32, rec19_33, rec19_34, rec19_35]

/-- The modulus of stage 19: 9240 * 115612344454231970283819921209. -/
def M19 : Nat := 9240 * 115612344454231970283819921209

-- Every base class has a record.
set_option maxRecDepth 400000 in
theorem data19_classes : ∀ s ∈ residualClasses, ∃ e ∈ data19, e.s = s := by
  decide

-- Every residue that is not allowed stores a progression with period 83 and
-- offset the residue.
set_option maxRecDepth 400000 in
theorem data19_cells : ∀ e ∈ data19, ∀ t < 83, e.a.getD t false = false →
    ∃ g, g ∈ e.f.getD t ([] : List Nine.Stage4Data.Prog4) ∧ g.P = 83 ∧ g.k = t := by
  decide

-- The facts of every stored face progression.
set_option maxRecDepth 400000 in
theorem data19_facts : ∀ e ∈ data19, ∀ c ∈ e.f, ∀ g ∈ c, FaceFacts 83 e.s g := by
  decide

-- The tables hold 2723 allowed residues and the records store 265
-- face progressions.
set_option maxRecDepth 400000 in
theorem counts19 :
    (data19.flatMap (fun e => e.a)).count true = 2723 ∧
      (data19.flatMap (fun e => e.f.flatMap id)).length = 265 := by
  decide

/-- An integer is undecided after stage 19 when it is undecided after stage
    18 and the residue of its index modulo 83 is allowed. -/
def Residual19 (n : Nat) : Prop :=
  Residual18 n ∧ InFaceTables data19 83 M19 n = true

/-- The cover of stage 19. -/
theorem reduce19 (n : Nat) (hn : 2 ≤ n) (h : ¬ Residual19 n) : Solvable n :=
  face_stage Residual18 reduce18 83 115612344454231970283819921209 M19 (by decide) (by decide) (by decide) (by decide)
    data19 data19_classes data19_cells data19_facts n hn h

/-- A least counterexample is undecided after stage 19. -/
theorem least19 (n : Nat) (hn : 2 ≤ n) (h : ¬ Solvable n) (_hmin : ∀ m, 2 ≤ m → m < n → Solvable m) :
    Residual19 n :=
  Classical.byContradiction (fun hc => h (reduce19 n hn hc))

#print axioms data19_classes
#print axioms data19_cells
#print axioms data19_facts
#print axioms counts19
#print axioms reduce19
#print axioms least19

end Nine.Stage19
