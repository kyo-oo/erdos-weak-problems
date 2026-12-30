import Proofs.Stage10

/- Stage 11: the prime 47 by faces (Proofs/Faces.lean).

   The records store 385 face progressions and the tables hold 1307
   allowed residues modulo 47. An integer is undecided after stage 11 when it
   is undecided after stage 10 and the residue of its index modulo 47 is
   allowed for its base class. Every integer at least two that is not undecided
   after stage 11 is solvable, and a least counterexample is undecided after
   stage 11. Every statement is unconditional. -/
namespace Nine.Stage11
open Nine.Fractions Nine.Straus Nine.Cover Nine.Faces Nine.Stage4Data Nine.Stage10

-- The thirty six records of the prime 47.
set_option maxRecDepth 400000 in
def rec11_0 : FaceRec :=
  { s := 1,
    a := [true, true, true, true, true, false, true, true, true, true, false, true, true, true, true, true, true, true, false, true, false, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, true, false, true, false, true, true, true, true, false, true],
    f := [[], [], [], [], [], [{ f := { a := 3, cp := 47, j := 0, c := 47, twoK := 4 }, P := 47, k := 5 }], [], [], [], [], [{ f := { a := 47, cp := 3, j := 2, c := 12, twoK := 8 }, P := 47, k := 10 }], [], [], [], [], [], [], [], [{ f := { a := 47, cp := 3, j := 0, c := 3, twoK := 4 }, P := 47, k := 18 }], [], [{ f := { a := 3, cp := 47, j := 0, c := 47, twoK := 4 }, P := 47, k := 20 }], [], [], [], [], [{ f := { a := 47, cp := 1, j := 0, c := 1, twoK := 4 }, P := 47, k := 25 }], [], [], [], [], [], [{ f := { a := 47, cp := 3, j := 1, c := 6, twoK := 8 }, P := 47, k := 31 }], [], [], [], [], [], [], [{ f := { a := 47, cp := 1, j := 2, c := 4, twoK := 8 }, P := 47, k := 38 }], [], [{ f := { a := 7, cp := 47, j := 0, c := 47, twoK := 4 }, P := 47, k := 40 }], [], [], [], [], [{ f := { a := 47, cp := 1, j := 1, c := 2, twoK := 8 }, P := 47, k := 45 }], []] }

set_option maxRecDepth 400000 in
def rec11_1 : FaceRec :=
  { s := 169,
    a := [true, true, true, true, false, true, true, true, true, true, true, true, false, true, false, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, true, false, true, false, true, true, true, true, false, true, true, true, true, true, true, false],
    f := [[], [], [], [], [{ f := { a := 47, cp := 3, j := 2, c := 12, twoK := 8 }, P := 47, k := 4 }], [], [], [], [], [], [], [], [{ f := { a := 47, cp := 3, j := 0, c := 3, twoK := 4 }, P := 47, k := 12 }], [], [{ f := { a := 3, cp := 47, j := 0, c := 47, twoK := 4 }, P := 47, k := 14 }], [], [], [], [], [{ f := { a := 47, cp := 1, j := 0, c := 1, twoK := 4 }, P := 47, k := 19 }], [], [], [], [], [], [{ f := { a := 47, cp := 3, j := 1, c := 6, twoK := 8 }, P := 47, k := 25 }], [], [], [], [], [], [], [{ f := { a := 47, cp := 1, j := 2, c := 4, twoK := 8 }, P := 47, k := 32 }], [], [{ f := { a := 7, cp := 47, j := 0, c := 47, twoK := 4 }, P := 47, k := 34 }], [], [], [], [], [{ f := { a := 47, cp := 1, j := 1, c := 2, twoK := 8 }, P := 47, k := 39 }], [], [], [], [], [], [], [{ f := { a := 3, cp := 47, j := 0, c := 47, twoK := 4 }, P := 47, k := 46 }]] }

set_option maxRecDepth 400000 in
def rec11_2 : FaceRec :=
  { s := 289,
    a := [true, false, true, false, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, true, false, true, false, true, true, true, true, false, false, true, false, false, false, false, false, true, true, true, true, false, true, true, true, true, true, true],
    f := [[], [{ f := { a := 47, cp := 3, j := 0, c := 3, twoK := 4 }, P := 47, k := 1 }], [], [{ f := { a := 3, cp := 47, j := 0, c := 47, twoK := 4 }, P := 47, k := 3 }], [], [], [], [], [{ f := { a := 47, cp := 1, j := 0, c := 1, twoK := 4 }, P := 47, k := 8 }], [], [], [], [], [], [{ f := { a := 47, cp := 3, j := 1, c := 6, twoK := 8 }, P := 47, k := 14 }], [], [], [], [], [], [], [{ f := { a := 47, cp := 1, j := 2, c := 4, twoK := 8 }, P := 47, k := 21 }], [], [{ f := { a := 7, cp := 47, j := 1, c := 94, twoK := 8 }, P := 47, k := 23 }], [], [], [], [], [{ f := { a := 47, cp := 1, j := 1, c := 2, twoK := 8 }, P := 47, k := 28 }], [{ f := { a := 47, cp := 21, j := 1, c := 42, twoK := 8 }, P := 47, k := 29 }], [], [{ f := { a := 47, cp := 7, j := 2, c := 28, twoK := 8 }, P := 47, k := 31 }], [{ f := { a := 47, cp := 21, j := 0, c := 21, twoK := 4 }, P := 47, k := 32 }], [{ f := { a := 47, cp := 7, j := 1, c := 14, twoK := 8 }, P := 47, k := 33 }], [{ f := { a := 47, cp := 7, j := 0, c := 7, twoK := 4 }, P := 47, k := 34 }], [{ f := { a := 3, cp := 47, j := 0, c := 47, twoK := 4 }, P := 47, k := 35 }], [], [], [], [], [{ f := { a := 47, cp := 3, j := 2, c := 12, twoK := 8 }, P := 47, k := 40 }], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec11_3 : FaceRec :=
  { s := 361,
    a := [true, true, true, true, true, false, true, false, true, true, true, true, false, true, true, true, true, true, true, false, true, true, true, true, false, true, true, true, true, true, true, true, false, true, false, true, true, true, true, false, true, true, true, true, true, false, true],
    f := [[], [], [], [], [], [{ f := { a := 47, cp := 1, j := 2, c := 4, twoK := 8 }, P := 47, k := 5 }], [], [{ f := { a := 7, cp := 47, j := 2, c := 188, twoK := 8 }, P := 47, k := 7 }], [], [], [], [], [{ f := { a := 47, cp := 1, j := 1, c := 2, twoK := 8 }, P := 47, k := 12 }], [], [], [], [], [], [], [{ f := { a := 3, cp := 47, j := 0, c := 47, twoK := 4 }, P := 47, k := 19 }], [], [], [], [], [{ f := { a := 47, cp := 3, j := 2, c := 12, twoK := 8 }, P := 47, k := 24 }], [], [], [], [], [], [], [], [{ f := { a := 47, cp := 3, j := 0, c := 3, twoK := 4 }, P := 47, k := 32 }], [], [{ f := { a := 3, cp := 47, j := 0, c := 47, twoK := 4 }, P := 47, k := 34 }], [], [], [], [], [{ f := { a := 47, cp := 1, j := 0, c := 1, twoK := 4 }, P := 47, k := 39 }], [], [], [], [], [], [{ f := { a := 47, cp := 3, j := 1, c := 6, twoK := 8 }, P := 47, k := 45 }], []] }

set_option maxRecDepth 400000 in
def rec11_4 : FaceRec :=
  { s := 529,
    a := [true, false, true, true, true, true, false, true, true, true, true, true, true, false, true, true, true, true, false, true, true, true, true, true, true, true, false, true, false, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, true, false],
    f := [[], [{ f := { a := 7, cp := 47, j := 2, c := 188, twoK := 8 }, P := 47, k := 1 }], [], [], [], [], [{ f := { a := 47, cp := 1, j := 1, c := 2, twoK := 8 }, P := 47, k := 6 }], [], [], [], [], [], [], [{ f := { a := 3, cp := 47, j := 0, c := 47, twoK := 4 }, P := 47, k := 13 }], [], [], [], [], [{ f := { a := 47, cp := 3, j := 2, c := 12, twoK := 8 }, P := 47, k := 18 }], [], [], [], [], [], [], [], [{ f := { a := 47, cp := 3, j := 0, c := 3, twoK := 4 }, P := 47, k := 26 }], [], [{ f := { a := 3, cp := 47, j := 0, c := 47, twoK := 4 }, P := 47, k := 28 }], [], [], [], [], [{ f := { a := 47, cp := 1, j := 0, c := 1, twoK := 4 }, P := 47, k := 33 }], [], [], [], [], [], [{ f := { a := 47, cp := 3, j := 1, c := 6, twoK := 8 }, P := 47, k := 39 }], [], [], [], [], [], [], [{ f := { a := 47, cp := 1, j := 2, c := 4, twoK := 8 }, P := 47, k := 46 }]] }

set_option maxRecDepth 400000 in
def rec11_5 : FaceRec :=
  { s := 841,
    a := [true, false, true, true, true, true, true, true, false, true, false, true, true, true, true, false, true, true, true, true, true, true, false, true, true, true, true, false, true, true, true, true, true, true, true, false, true, false, true, true, true, true, false, true, true, true, true],
    f := [[], [{ f := { a := 47, cp := 3, j := 1, c := 6, twoK := 8 }, P := 47, k := 1 }], [], [], [], [], [], [], [{ f := { a := 47, cp := 1, j := 2, c := 4, twoK := 8 }, P := 47, k := 8 }], [], [{ f := { a := 7, cp := 47, j := 0, c := 47, twoK := 4 }, P := 47, k := 10 }], [], [], [], [], [{ f := { a := 47, cp := 1, j := 1, c := 2, twoK := 8 }, P := 47, k := 15 }], [], [], [], [], [], [], [{ f := { a := 3, cp := 47, j := 0, c := 47, twoK := 4 }, P := 47, k := 22 }], [], [], [], [], [{ f := { a := 47, cp := 3, j := 2, c := 12, twoK := 8 }, P := 47, k := 27 }], [], [], [], [], [], [], [], [{ f := { a := 47, cp := 3, j := 0, c := 3, twoK := 4 }, P := 47, k := 35 }], [], [{ f := { a := 3, cp := 47, j := 0, c := 47, twoK := 4 }, P := 47, k := 37 }], [], [], [], [], [{ f := { a := 47, cp := 1, j := 0, c := 1, twoK := 4 }, P := 47, k := 42 }], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec11_6 : FaceRec :=
  { s := 961,
    a := [true, true, true, true, false, false, true, false, false, false, false, false, true, true, true, true, false, true, true, true, true, true, true, true, false, true, false, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, true, false, true, false],
    f := [[], [], [], [], [{ f := { a := 47, cp := 1, j := 1, c := 2, twoK := 8 }, P := 47, k := 4 }], [{ f := { a := 47, cp := 21, j := 1, c := 42, twoK := 8 }, P := 47, k := 5 }], [], [{ f := { a := 47, cp := 7, j := 2, c := 28, twoK := 8 }, P := 47, k := 7 }], [{ f := { a := 47, cp := 21, j := 0, c := 21, twoK := 4 }, P := 47, k := 8 }], [{ f := { a := 47, cp := 7, j := 1, c := 14, twoK := 8 }, P := 47, k := 9 }], [{ f := { a := 47, cp := 7, j := 0, c := 7, twoK := 4 }, P := 47, k := 10 }], [{ f := { a := 3, cp := 47, j := 0, c := 47, twoK := 4 }, P := 47, k := 11 }], [], [], [], [], [{ f := { a := 47, cp := 3, j := 2, c := 12, twoK := 8 }, P := 47, k := 16 }], [], [], [], [], [], [], [], [{ f := { a := 47, cp := 3, j := 0, c := 3, twoK := 4 }, P := 47, k := 24 }], [], [{ f := { a := 3, cp := 47, j := 0, c := 47, twoK := 4 }, P := 47, k := 26 }], [], [], [], [], [{ f := { a := 47, cp := 1, j := 0, c := 1, twoK := 4 }, P := 47, k := 31 }], [], [], [], [], [], [{ f := { a := 47, cp := 3, j := 1, c := 6, twoK := 8 }, P := 47, k := 37 }], [], [], [], [], [], [], [{ f := { a := 47, cp := 1, j := 2, c := 4, twoK := 8 }, P := 47, k := 44 }], [], [{ f := { a := 7, cp := 47, j := 1, c := 94, twoK := 8 }, P := 47, k := 46 }]] }

set_option maxRecDepth 400000 in
def rec11_7 : FaceRec :=
  { s := 1201,
    a := [true, true, false, true, false, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, true, false, true, false, true, true, true, true, false, true, true, true, true, true, true, false, true, true, true, true, false, true, true, true, true, true],
    f := [[], [], [{ f := { a := 47, cp := 3, j := 0, c := 3, twoK := 4 }, P := 47, k := 2 }], [], [{ f := { a := 3, cp := 47, j := 0, c := 47, twoK := 4 }, P := 47, k := 4 }], [], [], [], [], [{ f := { a := 47, cp := 1, j := 0, c := 1, twoK := 4 }, P := 47, k := 9 }], [], [], [], [], [], [{ f := { a := 47, cp := 3, j := 1, c := 6, twoK := 8 }, P := 47, k := 15 }], [], [], [], [], [], [], [{ f := { a := 47, cp := 1, j := 2, c := 4, twoK := 8 }, P := 47, k := 22 }], [], [{ f := { a := 7, cp := 47, j := 2, c := 188, twoK := 8 }, P := 47, k := 24 }], [], [], [], [], [{ f := { a := 47, cp := 1, j := 1, c := 2, twoK := 8 }, P := 47, k := 29 }], [], [], [], [], [], [], [{ f := { a := 3, cp := 47, j := 0, c := 47, twoK := 4 }, P := 47, k := 36 }], [], [], [], [], [{ f := { a := 47, cp := 3, j := 2, c := 12, twoK := 8 }, P := 47, k := 41 }], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec11_8 : FaceRec :=
  { s := 1369,
    a := [true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, true, false, true, false, true, true, true, true, false, true, true, true, true, true, true, false, true, true, true, true, false, true, true, true, true, true, true, true, false, true, false, true],
    f := [[], [], [], [{ f := { a := 47, cp := 1, j := 0, c := 1, twoK := 4 }, P := 47, k := 3 }], [], [], [], [], [], [{ f := { a := 47, cp := 3, j := 1, c := 6, twoK := 8 }, P := 47, k := 9 }], [], [], [], [], [], [], [{ f := { a := 47, cp := 1, j := 2, c := 4, twoK := 8 }, P := 47, k := 16 }], [], [{ f := { a := 7, cp := 47, j := 2, c := 188, twoK := 8 }, P := 47, k := 18 }], [], [], [], [], [{ f := { a := 47, cp := 1, j := 1, c := 2, twoK := 8 }, P := 47, k := 23 }], [], [], [], [], [], [], [{ f := { a := 3, cp := 47, j := 0, c := 47, twoK := 4 }, P := 47, k := 30 }], [], [], [], [], [{ f := { a := 47, cp := 3, j := 2, c := 12, twoK := 8 }, P := 47, k := 35 }], [], [], [], [], [], [], [], [{ f := { a := 47, cp := 3, j := 0, c := 3, twoK := 4 }, P := 47, k := 43 }], [], [{ f := { a := 3, cp := 47, j := 0, c := 47, twoK := 4 }, P := 47, k := 45 }], []] }

set_option maxRecDepth 400000 in
def rec11_9 : FaceRec :=
  { s := 1681,
    a := [true, true, true, true, true, false, true, false, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, true, false, true, false, true, true, true, true, false, true, true, true, true, true, true, false, true, true, true, true, false, true, true],
    f := [[], [], [], [], [], [{ f := { a := 47, cp := 3, j := 0, c := 3, twoK := 4 }, P := 47, k := 5 }], [], [{ f := { a := 3, cp := 47, j := 0, c := 47, twoK := 4 }, P := 47, k := 7 }], [], [], [], [], [{ f := { a := 47, cp := 1, j := 0, c := 1, twoK := 4 }, P := 47, k := 12 }], [], [], [], [], [], [{ f := { a := 47, cp := 3, j := 1, c := 6, twoK := 8 }, P := 47, k := 18 }], [], [], [], [], [], [], [{ f := { a := 47, cp := 1, j := 2, c := 4, twoK := 8 }, P := 47, k := 25 }], [], [{ f := { a := 7, cp := 47, j := 0, c := 47, twoK := 4 }, P := 47, k := 27 }], [], [], [], [], [{ f := { a := 47, cp := 1, j := 1, c := 2, twoK := 8 }, P := 47, k := 32 }], [], [], [], [], [], [], [{ f := { a := 3, cp := 47, j := 0, c := 47, twoK := 4 }, P := 47, k := 39 }], [], [], [], [], [{ f := { a := 47, cp := 3, j := 2, c := 12, twoK := 8 }, P := 47, k := 44 }], [], []] }

set_option maxRecDepth 400000 in
def rec11_10 : FaceRec :=
  { s := 1849,
    a := [true, false, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, true, false, true, false, true, true, true, true, false, true, true, true, true, true, true, false, true, true, true, true, false, true, true, true, true, true, true, true, false],
    f := [[], [{ f := { a := 3, cp := 47, j := 0, c := 47, twoK := 4 }, P := 47, k := 1 }], [], [], [], [], [{ f := { a := 47, cp := 1, j := 0, c := 1, twoK := 4 }, P := 47, k := 6 }], [], [], [], [], [], [{ f := { a := 47, cp := 3, j := 1, c := 6, twoK := 8 }, P := 47, k := 12 }], [], [], [], [], [], [], [{ f := { a := 47, cp := 1, j := 2, c := 4, twoK := 8 }, P := 47, k := 19 }], [], [{ f := { a := 7, cp := 47, j := 0, c := 47, twoK := 4 }, P := 47, k := 21 }], [], [], [], [], [{ f := { a := 47, cp := 1, j := 1, c := 2, twoK := 8 }, P := 47, k := 26 }], [], [], [], [], [], [], [{ f := { a := 3, cp := 47, j := 0, c := 47, twoK := 4 }, P := 47, k := 33 }], [], [], [], [], [{ f := { a := 47, cp := 3, j := 2, c := 12, twoK := 8 }, P := 47, k := 38 }], [], [], [], [], [], [], [], [{ f := { a := 47, cp := 3, j := 0, c := 3, twoK := 4 }, P := 47, k := 46 }]] }

set_option maxRecDepth 400000 in
def rec11_11 : FaceRec :=
  { s := 2041,
    a := [true, true, true, true, true, true, false, true, true, true, true, false, true, true, true, true, true, true, true, false, true, false, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, true, false, true, false, true, true, true, true, false],
    f := [[], [], [], [], [], [], [{ f := { a := 3, cp := 47, j := 0, c := 47, twoK := 4 }, P := 47, k := 6 }], [], [], [], [], [{ f := { a := 47, cp := 3, j := 2, c := 12, twoK := 8 }, P := 47, k := 11 }], [], [], [], [], [], [], [], [{ f := { a := 47, cp := 3, j := 0, c := 3, twoK := 4 }, P := 47, k := 19 }], [], [{ f := { a := 3, cp := 47, j := 0, c := 47, twoK := 4 }, P := 47, k := 21 }], [], [], [], [], [{ f := { a := 47, cp := 1, j := 0, c := 1, twoK := 4 }, P := 47, k := 26 }], [], [], [], [], [], [{ f := { a := 47, cp := 3, j := 1, c := 6, twoK := 8 }, P := 47, k := 32 }], [], [], [], [], [], [], [{ f := { a := 47, cp := 1, j := 2, c := 4, twoK := 8 }, P := 47, k := 39 }], [], [{ f := { a := 7, cp := 47, j := 2, c := 188, twoK := 8 }, P := 47, k := 41 }], [], [], [], [], [{ f := { a := 47, cp := 1, j := 1, c := 2, twoK := 8 }, P := 47, k := 46 }]] }

set_option maxRecDepth 400000 in
def rec11_12 : FaceRec :=
  { s := 2209,
    a := [false, true, true, true, true, false, true, true, true, true, true, true, true, false, true, false, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, true, false, true, false, true, true, true, true, false, true, true, true, true, true, true],
    f := [[{ f := { a := 3, cp := 47, j := 0, c := 47, twoK := 4 }, P := 47, k := 0 }], [], [], [], [], [{ f := { a := 47, cp := 3, j := 2, c := 12, twoK := 8 }, P := 47, k := 5 }], [], [], [], [], [], [], [], [{ f := { a := 47, cp := 3, j := 0, c := 3, twoK := 4 }, P := 47, k := 13 }], [], [{ f := { a := 3, cp := 47, j := 0, c := 47, twoK := 4 }, P := 47, k := 15 }], [], [], [], [], [{ f := { a := 47, cp := 1, j := 0, c := 1, twoK := 4 }, P := 47, k := 20 }], [], [], [], [], [], [{ f := { a := 47, cp := 3, j := 1, c := 6, twoK := 8 }, P := 47, k := 26 }], [], [], [], [], [], [], [{ f := { a := 47, cp := 1, j := 2, c := 4, twoK := 8 }, P := 47, k := 33 }], [], [{ f := { a := 7, cp := 47, j := 2, c := 188, twoK := 8 }, P := 47, k := 35 }], [], [], [], [], [{ f := { a := 47, cp := 1, j := 1, c := 2, twoK := 8 }, P := 47, k := 40 }], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec11_13 : FaceRec :=
  { s := 2521,
    a := [true, true, false, true, true, true, true, true, true, false, true, true, true, true, false, false, true, true, true, true, true, true, false, true, false, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, true, false, true, false, true, true],
    f := [[], [], [{ f := { a := 47, cp := 1, j := 1, c := 2, twoK := 8 }, P := 47, k := 2 }], [], [], [], [], [], [], [{ f := { a := 3, cp := 47, j := 0, c := 47, twoK := 4 }, P := 47, k := 9 }], [], [], [], [], [{ f := { a := 47, cp := 3, j := 2, c := 12, twoK := 8 }, P := 47, k := 14 }], [{ f := { a := 3619, cp := 5, j := 0, c := 5, twoK := 4 }, P := 47, k := 15 }], [], [], [], [], [], [], [{ f := { a := 47, cp := 3, j := 0, c := 3, twoK := 4 }, P := 47, k := 22 }], [], [{ f := { a := 3, cp := 47, j := 0, c := 47, twoK := 4 }, P := 47, k := 24 }], [], [], [], [], [{ f := { a := 47, cp := 1, j := 0, c := 1, twoK := 4 }, P := 47, k := 29 }], [], [], [], [], [], [{ f := { a := 47, cp := 3, j := 1, c := 6, twoK := 8 }, P := 47, k := 35 }], [], [], [], [], [], [], [{ f := { a := 47, cp := 1, j := 2, c := 4, twoK := 8 }, P := 47, k := 42 }], [], [{ f := { a := 7, cp := 47, j := 0, c := 47, twoK := 4 }, P := 47, k := 44 }], [], []] }

set_option maxRecDepth 400000 in
def rec11_14 : FaceRec :=
  { s := 2641,
    a := [true, true, true, false, true, true, true, true, true, true, true, false, true, false, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, true, false, true, false, true, true, true, true, false, false, true, false, false, false, false, false, true],
    f := [[], [], [], [{ f := { a := 47, cp := 3, j := 2, c := 12, twoK := 8 }, P := 47, k := 3 }], [], [], [], [], [], [], [], [{ f := { a := 47, cp := 3, j := 0, c := 3, twoK := 4 }, P := 47, k := 11 }], [], [{ f := { a := 3, cp := 47, j := 0, c := 47, twoK := 4 }, P := 47, k := 13 }], [], [], [], [], [{ f := { a := 47, cp := 1, j := 0, c := 1, twoK := 4 }, P := 47, k := 18 }], [], [], [], [], [], [{ f := { a := 47, cp := 3, j := 1, c := 6, twoK := 8 }, P := 47, k := 24 }], [], [], [], [], [], [], [{ f := { a := 47, cp := 1, j := 2, c := 4, twoK := 8 }, P := 47, k := 31 }], [], [{ f := { a := 7, cp := 47, j := 1, c := 94, twoK := 8 }, P := 47, k := 33 }], [], [], [], [], [{ f := { a := 47, cp := 1, j := 1, c := 2, twoK := 8 }, P := 47, k := 38 }], [{ f := { a := 47, cp := 21, j := 1, c := 42, twoK := 8 }, P := 47, k := 39 }], [], [{ f := { a := 47, cp := 7, j := 2, c := 28, twoK := 8 }, P := 47, k := 41 }], [{ f := { a := 47, cp := 21, j := 0, c := 21, twoK := 4 }, P := 47, k := 42 }], [{ f := { a := 47, cp := 7, j := 1, c := 14, twoK := 8 }, P := 47, k := 43 }], [{ f := { a := 47, cp := 7, j := 0, c := 7, twoK := 4 }, P := 47, k := 44 }], [{ f := { a := 3, cp := 47, j := 0, c := 47, twoK := 4 }, P := 47, k := 45 }], []] }

set_option maxRecDepth 400000 in
def rec11_15 : FaceRec :=
  { s := 2689,
    a := [true, true, true, false, true, true, true, true, false, true, true, true, true, true, true, true, false, true, false, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, true, false, true, false, true, true, true, true, false, true, true, true],
    f := [[], [], [], [{ f := { a := 3, cp := 47, j := 0, c := 47, twoK := 4 }, P := 47, k := 3 }], [], [], [], [], [{ f := { a := 47, cp := 3, j := 2, c := 12, twoK := 8 }, P := 47, k := 8 }], [], [], [], [], [], [], [], [{ f := { a := 47, cp := 3, j := 0, c := 3, twoK := 4 }, P := 47, k := 16 }], [], [{ f := { a := 3, cp := 47, j := 0, c := 47, twoK := 4 }, P := 47, k := 18 }], [], [], [], [], [{ f := { a := 47, cp := 1, j := 0, c := 1, twoK := 4 }, P := 47, k := 23 }], [], [], [], [], [], [{ f := { a := 47, cp := 3, j := 1, c := 6, twoK := 8 }, P := 47, k := 29 }], [], [], [], [], [], [], [{ f := { a := 47, cp := 1, j := 2, c := 4, twoK := 8 }, P := 47, k := 36 }], [], [{ f := { a := 7, cp := 47, j := 0, c := 47, twoK := 4 }, P := 47, k := 38 }], [], [], [], [], [{ f := { a := 47, cp := 1, j := 1, c := 2, twoK := 8 }, P := 47, k := 43 }], [], [], []] }

set_option maxRecDepth 400000 in
def rec11_16 : FaceRec :=
  { s := 2809,
    a := [true, true, true, true, true, false, true, false, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, true, false, true, false, true, true, true, true, false, false, true, false, false, false, false, false, true, true, true, true, false, true, true],
    f := [[], [], [], [], [], [{ f := { a := 47, cp := 3, j := 0, c := 3, twoK := 4 }, P := 47, k := 5 }], [], [{ f := { a := 3, cp := 47, j := 0, c := 47, twoK := 4 }, P := 47, k := 7 }], [], [], [], [], [{ f := { a := 47, cp := 1, j := 0, c := 1, twoK := 4 }, P := 47, k := 12 }], [], [], [], [], [], [{ f := { a := 47, cp := 3, j := 1, c := 6, twoK := 8 }, P := 47, k := 18 }], [], [], [], [], [], [], [{ f := { a := 47, cp := 1, j := 2, c := 4, twoK := 8 }, P := 47, k := 25 }], [], [{ f := { a := 7, cp := 47, j := 1, c := 94, twoK := 8 }, P := 47, k := 27 }], [], [], [], [], [{ f := { a := 47, cp := 1, j := 1, c := 2, twoK := 8 }, P := 47, k := 32 }], [{ f := { a := 47, cp := 21, j := 1, c := 42, twoK := 8 }, P := 47, k := 33 }], [], [{ f := { a := 47, cp := 7, j := 2, c := 28, twoK := 8 }, P := 47, k := 35 }], [{ f := { a := 47, cp := 21, j := 0, c := 21, twoK := 4 }, P := 47, k := 36 }], [{ f := { a := 47, cp := 7, j := 1, c := 14, twoK := 8 }, P := 47, k := 37 }], [{ f := { a := 47, cp := 7, j := 0, c := 7, twoK := 4 }, P := 47, k := 38 }], [{ f := { a := 3, cp := 47, j := 0, c := 47, twoK := 4 }, P := 47, k := 39 }], [], [], [], [], [{ f := { a := 47, cp := 3, j := 2, c := 12, twoK := 8 }, P := 47, k := 44 }], [], []] }

set_option maxRecDepth 400000 in
def rec11_17 : FaceRec :=
  { s := 3361,
    a := [true, true, true, true, true, false, true, true, true, true, true, true, false, true, false, true, true, true, true, false, true, true, true, true, true, true, false, true, true, true, true, false, true, true, true, true, true, true, true, false, true, false, true, true, true, true, false],
    f := [[], [], [], [], [], [{ f := { a := 47, cp := 3, j := 1, c := 6, twoK := 8 }, P := 47, k := 5 }], [], [], [], [], [], [], [{ f := { a := 47, cp := 1, j := 2, c := 4, twoK := 8 }, P := 47, k := 12 }], [], [{ f := { a := 7, cp := 47, j := 0, c := 47, twoK := 4 }, P := 47, k := 14 }], [], [], [], [], [{ f := { a := 47, cp := 1, j := 1, c := 2, twoK := 8 }, P := 47, k := 19 }], [], [], [], [], [], [], [{ f := { a := 3, cp := 47, j := 0, c := 47, twoK := 4 }, P := 47, k := 26 }], [], [], [], [], [{ f := { a := 47, cp := 3, j := 2, c := 12, twoK := 8 }, P := 47, k := 31 }], [], [], [], [], [], [], [], [{ f := { a := 47, cp := 3, j := 0, c := 3, twoK := 4 }, P := 47, k := 39 }], [], [{ f := { a := 3, cp := 47, j := 0, c := 47, twoK := 4 }, P := 47, k := 41 }], [], [], [], [], [{ f := { a := 47, cp := 1, j := 0, c := 1, twoK := 4 }, P := 47, k := 46 }]] }

set_option maxRecDepth 400000 in
def rec11_18 : FaceRec :=
  { s := 3481,
    a := [true, false, true, false, true, true, true, true, false, false, true, false, false, false, false, false, true, true, true, true, false, true, true, true, true, true, true, true, false, true, false, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true],
    f := [[], [{ f := { a := 47, cp := 1, j := 2, c := 4, twoK := 8 }, P := 47, k := 1 }], [], [{ f := { a := 7, cp := 47, j := 1, c := 94, twoK := 8 }, P := 47, k := 3 }], [], [], [], [], [{ f := { a := 47, cp := 1, j := 1, c := 2, twoK := 8 }, P := 47, k := 8 }], [{ f := { a := 47, cp := 21, j := 1, c := 42, twoK := 8 }, P := 47, k := 9 }], [], [{ f := { a := 47, cp := 7, j := 2, c := 28, twoK := 8 }, P := 47, k := 11 }], [{ f := { a := 47, cp := 21, j := 0, c := 21, twoK := 4 }, P := 47, k := 12 }], [{ f := { a := 47, cp := 7, j := 1, c := 14, twoK := 8 }, P := 47, k := 13 }], [{ f := { a := 47, cp := 7, j := 0, c := 7, twoK := 4 }, P := 47, k := 14 }], [{ f := { a := 3, cp := 47, j := 0, c := 47, twoK := 4 }, P := 47, k := 15 }], [], [], [], [], [{ f := { a := 47, cp := 3, j := 2, c := 12, twoK := 8 }, P := 47, k := 20 }], [], [], [], [], [], [], [], [{ f := { a := 47, cp := 3, j := 0, c := 3, twoK := 4 }, P := 47, k := 28 }], [], [{ f := { a := 3, cp := 47, j := 0, c := 47, twoK := 4 }, P := 47, k := 30 }], [], [], [], [], [{ f := { a := 47, cp := 1, j := 0, c := 1, twoK := 4 }, P := 47, k := 35 }], [], [], [], [], [], [{ f := { a := 47, cp := 3, j := 1, c := 6, twoK := 8 }, P := 47, k := 41 }], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec11_19 : FaceRec :=
  { s := 3529,
    a := [true, true, true, true, true, true, false, true, false, true, true, true, true, false, true, true, true, true, true, true, false, true, true, true, true, false, true, true, true, true, true, true, true, false, true, false, true, true, true, true, false, true, true, true, true, true, false],
    f := [[], [], [], [], [], [], [{ f := { a := 47, cp := 1, j := 2, c := 4, twoK := 8 }, P := 47, k := 6 }], [], [{ f := { a := 7, cp := 47, j := 0, c := 47, twoK := 4 }, P := 47, k := 8 }], [], [], [], [], [{ f := { a := 47, cp := 1, j := 1, c := 2, twoK := 8 }, P := 47, k := 13 }], [], [], [], [], [], [], [{ f := { a := 3, cp := 47, j := 0, c := 47, twoK := 4 }, P := 47, k := 20 }], [], [], [], [], [{ f := { a := 47, cp := 3, j := 2, c := 12, twoK := 8 }, P := 47, k := 25 }], [], [], [], [], [], [], [], [{ f := { a := 47, cp := 3, j := 0, c := 3, twoK := 4 }, P := 47, k := 33 }], [], [{ f := { a := 3, cp := 47, j := 0, c := 47, twoK := 4 }, P := 47, k := 35 }], [], [], [], [], [{ f := { a := 47, cp := 1, j := 0, c := 1, twoK := 4 }, P := 47, k := 40 }], [], [], [], [], [], [{ f := { a := 47, cp := 3, j := 1, c := 6, twoK := 8 }, P := 47, k := 46 }]] }

set_option maxRecDepth 400000 in
def rec11_20 : FaceRec :=
  { s := 3721,
    a := [true, true, true, true, true, true, false, true, false, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, true, false, true, false, true, true, true, true, false, true, true, true, true, true, true, false, true, true, true, true, false, true],
    f := [[], [], [], [], [], [], [{ f := { a := 47, cp := 3, j := 0, c := 3, twoK := 4 }, P := 47, k := 6 }], [], [{ f := { a := 3, cp := 47, j := 0, c := 47, twoK := 4 }, P := 47, k := 8 }], [], [], [], [], [{ f := { a := 47, cp := 1, j := 0, c := 1, twoK := 4 }, P := 47, k := 13 }], [], [], [], [], [], [{ f := { a := 47, cp := 3, j := 1, c := 6, twoK := 8 }, P := 47, k := 19 }], [], [], [], [], [], [], [{ f := { a := 47, cp := 1, j := 2, c := 4, twoK := 8 }, P := 47, k := 26 }], [], [{ f := { a := 7, cp := 47, j := 2, c := 188, twoK := 8 }, P := 47, k := 28 }], [], [], [], [], [{ f := { a := 47, cp := 1, j := 1, c := 2, twoK := 8 }, P := 47, k := 33 }], [], [], [], [], [], [], [{ f := { a := 3, cp := 47, j := 0, c := 47, twoK := 4 }, P := 47, k := 40 }], [], [], [], [], [{ f := { a := 47, cp := 3, j := 2, c := 12, twoK := 8 }, P := 47, k := 45 }], []] }

set_option maxRecDepth 400000 in
def rec11_21 : FaceRec :=
  { s := 4321,
    a := [false, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, true, false, true, false, true, true, true, true, false, false, true, false, false, false, false, false, true, true, true, true, false, true, true, true, true, true, true, true, false, true],
    f := [[{ f := { a := 3, cp := 47, j := 0, c := 47, twoK := 4 }, P := 47, k := 0 }], [], [], [], [], [{ f := { a := 47, cp := 1, j := 0, c := 1, twoK := 4 }, P := 47, k := 5 }], [], [], [], [], [], [{ f := { a := 47, cp := 3, j := 1, c := 6, twoK := 8 }, P := 47, k := 11 }], [], [], [], [], [], [], [{ f := { a := 47, cp := 1, j := 2, c := 4, twoK := 8 }, P := 47, k := 18 }], [], [{ f := { a := 7, cp := 47, j := 1, c := 94, twoK := 8 }, P := 47, k := 20 }], [], [], [], [], [{ f := { a := 47, cp := 1, j := 1, c := 2, twoK := 8 }, P := 47, k := 25 }], [{ f := { a := 47, cp := 21, j := 1, c := 42, twoK := 8 }, P := 47, k := 26 }], [], [{ f := { a := 47, cp := 7, j := 2, c := 28, twoK := 8 }, P := 47, k := 28 }], [{ f := { a := 47, cp := 21, j := 0, c := 21, twoK := 4 }, P := 47, k := 29 }], [{ f := { a := 47, cp := 7, j := 1, c := 14, twoK := 8 }, P := 47, k := 30 }], [{ f := { a := 47, cp := 7, j := 0, c := 7, twoK := 4 }, P := 47, k := 31 }], [{ f := { a := 3, cp := 47, j := 0, c := 47, twoK := 4 }, P := 47, k := 32 }], [], [], [], [], [{ f := { a := 47, cp := 3, j := 2, c := 12, twoK := 8 }, P := 47, k := 37 }], [], [], [], [], [], [], [], [{ f := { a := 47, cp := 3, j := 0, c := 3, twoK := 4 }, P := 47, k := 45 }], []] }

set_option maxRecDepth 400000 in
def rec11_22 : FaceRec :=
  { s := 4489,
    a := [true, true, true, true, true, false, true, true, true, true, true, true, false, true, false, true, true, true, true, false, false, true, false, false, false, false, false, true, true, true, true, false, true, true, true, true, true, true, true, false, true, false, true, true, true, true, false],
    f := [[], [], [], [], [], [{ f := { a := 47, cp := 3, j := 1, c := 6, twoK := 8 }, P := 47, k := 5 }], [], [], [], [], [], [], [{ f := { a := 47, cp := 1, j := 2, c := 4, twoK := 8 }, P := 47, k := 12 }], [], [{ f := { a := 7, cp := 47, j := 1, c := 94, twoK := 8 }, P := 47, k := 14 }], [], [], [], [], [{ f := { a := 47, cp := 1, j := 1, c := 2, twoK := 8 }, P := 47, k := 19 }], [{ f := { a := 47, cp := 21, j := 1, c := 42, twoK := 8 }, P := 47, k := 20 }], [], [{ f := { a := 47, cp := 7, j := 2, c := 28, twoK := 8 }, P := 47, k := 22 }], [{ f := { a := 47, cp := 21, j := 0, c := 21, twoK := 4 }, P := 47, k := 23 }], [{ f := { a := 47, cp := 7, j := 1, c := 14, twoK := 8 }, P := 47, k := 24 }], [{ f := { a := 47, cp := 7, j := 0, c := 7, twoK := 4 }, P := 47, k := 25 }], [{ f := { a := 3, cp := 47, j := 0, c := 47, twoK := 4 }, P := 47, k := 26 }], [], [], [], [], [{ f := { a := 47, cp := 3, j := 2, c := 12, twoK := 8 }, P := 47, k := 31 }], [], [], [], [], [], [], [], [{ f := { a := 47, cp := 3, j := 0, c := 3, twoK := 4 }, P := 47, k := 39 }], [], [{ f := { a := 3, cp := 47, j := 0, c := 47, twoK := 4 }, P := 47, k := 41 }], [], [], [], [], [{ f := { a := 47, cp := 1, j := 0, c := 1, twoK := 4 }, P := 47, k := 46 }]] }

set_option maxRecDepth 400000 in
def rec11_23 : FaceRec :=
  { s := 5041,
    a := [true, false, true, true, true, true, false, true, true, true, true, true, true, false, true, true, true, true, false, true, true, true, true, true, true, true, false, true, false, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, true, false],
    f := [[], [{ f := { a := 7, cp := 47, j := 0, c := 47, twoK := 4 }, P := 47, k := 1 }], [], [], [], [], [{ f := { a := 47, cp := 1, j := 1, c := 2, twoK := 8 }, P := 47, k := 6 }], [], [], [], [], [], [], [{ f := { a := 3, cp := 47, j := 0, c := 47, twoK := 4 }, P := 47, k := 13 }], [], [], [], [], [{ f := { a := 47, cp := 3, j := 2, c := 12, twoK := 8 }, P := 47, k := 18 }], [], [], [], [], [], [], [], [{ f := { a := 47, cp := 3, j := 0, c := 3, twoK := 4 }, P := 47, k := 26 }], [], [{ f := { a := 3, cp := 47, j := 0, c := 47, twoK := 4 }, P := 47, k := 28 }], [], [], [], [], [{ f := { a := 47, cp := 1, j := 0, c := 1, twoK := 4 }, P := 47, k := 33 }], [], [], [], [], [], [{ f := { a := 47, cp := 3, j := 1, c := 6, twoK := 8 }, P := 47, k := 39 }], [], [], [], [], [], [], [{ f := { a := 47, cp := 1, j := 2, c := 4, twoK := 8 }, P := 47, k := 46 }]] }

set_option maxRecDepth 400000 in
def rec11_24 : FaceRec :=
  { s := 5161,
    a := [false, false, false, true, true, true, true, false, true, true, true, true, true, true, true, false, true, false, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, true, false, true, false, true, true, true, true, false, false, true, false, false],
    f := [[{ f := { a := 47, cp := 7, j := 1, c := 14, twoK := 8 }, P := 47, k := 0 }], [{ f := { a := 47, cp := 7, j := 0, c := 7, twoK := 4 }, P := 47, k := 1 }], [{ f := { a := 3, cp := 47, j := 0, c := 47, twoK := 4 }, P := 47, k := 2 }], [], [], [], [], [{ f := { a := 47, cp := 3, j := 2, c := 12, twoK := 8 }, P := 47, k := 7 }], [], [], [], [], [], [], [], [{ f := { a := 47, cp := 3, j := 0, c := 3, twoK := 4 }, P := 47, k := 15 }], [], [{ f := { a := 3, cp := 47, j := 0, c := 47, twoK := 4 }, P := 47, k := 17 }], [], [], [], [], [{ f := { a := 47, cp := 1, j := 0, c := 1, twoK := 4 }, P := 47, k := 22 }], [], [], [], [], [], [{ f := { a := 47, cp := 3, j := 1, c := 6, twoK := 8 }, P := 47, k := 28 }], [], [], [], [], [], [], [{ f := { a := 47, cp := 1, j := 2, c := 4, twoK := 8 }, P := 47, k := 35 }], [], [{ f := { a := 7, cp := 47, j := 1, c := 94, twoK := 8 }, P := 47, k := 37 }], [], [], [], [], [{ f := { a := 47, cp := 1, j := 1, c := 2, twoK := 8 }, P := 47, k := 42 }], [{ f := { a := 47, cp := 21, j := 1, c := 42, twoK := 8 }, P := 47, k := 43 }], [], [{ f := { a := 47, cp := 7, j := 2, c := 28, twoK := 8 }, P := 47, k := 45 }], [{ f := { a := 47, cp := 21, j := 0, c := 21, twoK := 4 }, P := 47, k := 46 }]] }

set_option maxRecDepth 400000 in
def rec11_25 : FaceRec :=
  { s := 5329,
    a := [true, false, true, true, true, true, true, true, true, false, true, false, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, true, false, true, false, true, true, true, true, false, false, true, false, false, false, false, false, true, true, true],
    f := [[], [{ f := { a := 47, cp := 3, j := 2, c := 12, twoK := 8 }, P := 47, k := 1 }], [], [], [], [], [], [], [], [{ f := { a := 47, cp := 3, j := 0, c := 3, twoK := 4 }, P := 47, k := 9 }], [], [{ f := { a := 3, cp := 47, j := 0, c := 47, twoK := 4 }, P := 47, k := 11 }], [], [], [], [], [{ f := { a := 47, cp := 1, j := 0, c := 1, twoK := 4 }, P := 47, k := 16 }], [], [], [], [], [], [{ f := { a := 47, cp := 3, j := 1, c := 6, twoK := 8 }, P := 47, k := 22 }], [], [], [], [], [], [], [{ f := { a := 47, cp := 1, j := 2, c := 4, twoK := 8 }, P := 47, k := 29 }], [], [{ f := { a := 7, cp := 47, j := 1, c := 94, twoK := 8 }, P := 47, k := 31 }], [], [], [], [], [{ f := { a := 47, cp := 1, j := 1, c := 2, twoK := 8 }, P := 47, k := 36 }], [{ f := { a := 47, cp := 21, j := 1, c := 42, twoK := 8 }, P := 47, k := 37 }], [], [{ f := { a := 47, cp := 7, j := 2, c := 28, twoK := 8 }, P := 47, k := 39 }], [{ f := { a := 47, cp := 21, j := 0, c := 21, twoK := 4 }, P := 47, k := 40 }], [{ f := { a := 47, cp := 7, j := 1, c := 14, twoK := 8 }, P := 47, k := 41 }], [{ f := { a := 47, cp := 7, j := 0, c := 7, twoK := 4 }, P := 47, k := 42 }], [{ f := { a := 3, cp := 47, j := 0, c := 47, twoK := 4 }, P := 47, k := 43 }], [], [], []] }

set_option maxRecDepth 400000 in
def rec11_26 : FaceRec :=
  { s := 5569,
    a := [false, true, true, true, true, true, true, false, true, false, true, true, true, true, false, true, true, true, true, true, true, false, true, true, true, true, false, true, true, true, true, true, true, true, false, true, false, true, true, true, true, false, true, true, true, true, true],
    f := [[{ f := { a := 47, cp := 3, j := 1, c := 6, twoK := 8 }, P := 47, k := 0 }], [], [], [], [], [], [], [{ f := { a := 47, cp := 1, j := 2, c := 4, twoK := 8 }, P := 47, k := 7 }], [], [{ f := { a := 7, cp := 47, j := 2, c := 188, twoK := 8 }, P := 47, k := 9 }], [], [], [], [], [{ f := { a := 47, cp := 1, j := 1, c := 2, twoK := 8 }, P := 47, k := 14 }], [], [], [], [], [], [], [{ f := { a := 3, cp := 47, j := 0, c := 47, twoK := 4 }, P := 47, k := 21 }], [], [], [], [], [{ f := { a := 47, cp := 3, j := 2, c := 12, twoK := 8 }, P := 47, k := 26 }], [], [], [], [], [], [], [], [{ f := { a := 47, cp := 3, j := 0, c := 3, twoK := 4 }, P := 47, k := 34 }], [], [{ f := { a := 3, cp := 47, j := 0, c := 47, twoK := 4 }, P := 47, k := 36 }], [], [], [], [], [{ f := { a := 47, cp := 1, j := 0, c := 1, twoK := 4 }, P := 47, k := 41 }], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec11_27 : FaceRec :=
  { s := 6001,
    a := [true, true, true, true, true, false, true, false, true, true, true, true, false, false, true, false, false, false, false, false, true, true, true, true, false, true, true, true, true, true, true, true, false, true, false, true, true, true, true, false, true, true, true, true, true, false, true],
    f := [[], [], [], [], [], [{ f := { a := 47, cp := 1, j := 2, c := 4, twoK := 8 }, P := 47, k := 5 }], [], [{ f := { a := 7, cp := 47, j := 1, c := 94, twoK := 8 }, P := 47, k := 7 }], [], [], [], [], [{ f := { a := 47, cp := 1, j := 1, c := 2, twoK := 8 }, P := 47, k := 12 }], [{ f := { a := 47, cp := 21, j := 1, c := 42, twoK := 8 }, P := 47, k := 13 }], [], [{ f := { a := 47, cp := 7, j := 2, c := 28, twoK := 8 }, P := 47, k := 15 }], [{ f := { a := 47, cp := 21, j := 0, c := 21, twoK := 4 }, P := 47, k := 16 }], [{ f := { a := 47, cp := 7, j := 1, c := 14, twoK := 8 }, P := 47, k := 17 }], [{ f := { a := 47, cp := 7, j := 0, c := 7, twoK := 4 }, P := 47, k := 18 }], [{ f := { a := 3, cp := 47, j := 0, c := 47, twoK := 4 }, P := 47, k := 19 }], [], [], [], [], [{ f := { a := 47, cp := 3, j := 2, c := 12, twoK := 8 }, P := 47, k := 24 }], [], [], [], [], [], [], [], [{ f := { a := 47, cp := 3, j := 0, c := 3, twoK := 4 }, P := 47, k := 32 }], [], [{ f := { a := 3, cp := 47, j := 0, c := 47, twoK := 4 }, P := 47, k := 34 }], [], [], [], [], [{ f := { a := 47, cp := 1, j := 0, c := 1, twoK := 4 }, P := 47, k := 39 }], [], [], [], [], [], [{ f := { a := 47, cp := 3, j := 1, c := 6, twoK := 8 }, P := 47, k := 45 }], []] }

set_option maxRecDepth 400000 in
def rec11_28 : FaceRec :=
  { s := 6169,
    a := [true, false, true, true, true, true, false, false, true, false, false, false, false, false, true, true, true, true, false, true, true, true, true, true, true, true, false, true, false, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, true, false],
    f := [[], [{ f := { a := 7, cp := 47, j := 1, c := 94, twoK := 8 }, P := 47, k := 1 }], [], [], [], [], [{ f := { a := 47, cp := 1, j := 1, c := 2, twoK := 8 }, P := 47, k := 6 }], [{ f := { a := 47, cp := 21, j := 1, c := 42, twoK := 8 }, P := 47, k := 7 }], [], [{ f := { a := 47, cp := 7, j := 2, c := 28, twoK := 8 }, P := 47, k := 9 }], [{ f := { a := 47, cp := 21, j := 0, c := 21, twoK := 4 }, P := 47, k := 10 }], [{ f := { a := 47, cp := 7, j := 1, c := 14, twoK := 8 }, P := 47, k := 11 }], [{ f := { a := 47, cp := 7, j := 0, c := 7, twoK := 4 }, P := 47, k := 12 }], [{ f := { a := 3, cp := 47, j := 0, c := 47, twoK := 4 }, P := 47, k := 13 }], [], [], [], [], [{ f := { a := 47, cp := 3, j := 2, c := 12, twoK := 8 }, P := 47, k := 18 }], [], [], [], [], [], [], [], [{ f := { a := 47, cp := 3, j := 0, c := 3, twoK := 4 }, P := 47, k := 26 }], [], [{ f := { a := 3, cp := 47, j := 0, c := 47, twoK := 4 }, P := 47, k := 28 }], [], [], [], [], [{ f := { a := 47, cp := 1, j := 0, c := 1, twoK := 4 }, P := 47, k := 33 }], [], [], [], [], [], [{ f := { a := 47, cp := 3, j := 1, c := 6, twoK := 8 }, P := 47, k := 39 }], [], [], [], [], [], [], [{ f := { a := 47, cp := 1, j := 2, c := 4, twoK := 8 }, P := 47, k := 46 }]] }

set_option maxRecDepth 400000 in
def rec11_29 : FaceRec :=
  { s := 6241,
    a := [true, true, false, true, true, true, true, true, true, true, false, true, false, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, true, false, true, false, true, true, true, true, false, true, true, true, true, true, true, false, true, true],
    f := [[], [], [{ f := { a := 47, cp := 3, j := 2, c := 12, twoK := 8 }, P := 47, k := 2 }], [], [], [], [], [], [], [], [{ f := { a := 47, cp := 3, j := 0, c := 3, twoK := 4 }, P := 47, k := 10 }], [], [{ f := { a := 3, cp := 47, j := 0, c := 47, twoK := 4 }, P := 47, k := 12 }], [], [], [], [], [{ f := { a := 47, cp := 1, j := 0, c := 1, twoK := 4 }, P := 47, k := 17 }], [], [], [], [], [], [{ f := { a := 47, cp := 3, j := 1, c := 6, twoK := 8 }, P := 47, k := 23 }], [], [], [], [], [], [], [{ f := { a := 47, cp := 1, j := 2, c := 4, twoK := 8 }, P := 47, k := 30 }], [], [{ f := { a := 7, cp := 47, j := 2, c := 188, twoK := 8 }, P := 47, k := 32 }], [], [], [], [], [{ f := { a := 47, cp := 1, j := 1, c := 2, twoK := 8 }, P := 47, k := 37 }], [], [], [], [], [], [], [{ f := { a := 3, cp := 47, j := 0, c := 47, twoK := 4 }, P := 47, k := 44 }], [], []] }

set_option maxRecDepth 400000 in
def rec11_30 : FaceRec :=
  { s := 6889,
    a := [true, true, true, true, true, true, true, false, true, false, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, true, false, true, false, true, true, true, true, false, true, true, true, true, true, true, false, true, true, true, true, false],
    f := [[], [], [], [], [], [], [], [{ f := { a := 47, cp := 3, j := 0, c := 3, twoK := 4 }, P := 47, k := 7 }], [], [{ f := { a := 3, cp := 47, j := 0, c := 47, twoK := 4 }, P := 47, k := 9 }], [], [], [], [], [{ f := { a := 47, cp := 1, j := 0, c := 1, twoK := 4 }, P := 47, k := 14 }], [], [], [], [], [], [{ f := { a := 47, cp := 3, j := 1, c := 6, twoK := 8 }, P := 47, k := 20 }], [], [], [], [], [], [], [{ f := { a := 47, cp := 1, j := 2, c := 4, twoK := 8 }, P := 47, k := 27 }], [], [{ f := { a := 7, cp := 47, j := 0, c := 47, twoK := 4 }, P := 47, k := 29 }], [], [], [], [], [{ f := { a := 47, cp := 1, j := 1, c := 2, twoK := 8 }, P := 47, k := 34 }], [], [], [], [], [], [], [{ f := { a := 3, cp := 47, j := 0, c := 47, twoK := 4 }, P := 47, k := 41 }], [], [], [], [], [{ f := { a := 47, cp := 3, j := 2, c := 12, twoK := 8 }, P := 47, k := 46 }]] }

set_option maxRecDepth 400000 in
def rec11_31 : FaceRec :=
  { s := 7561,
    a := [true, true, true, false, true, false, true, true, true, true, false, true, true, true, true, true, true, false, true, true, true, true, false, true, true, true, true, true, true, true, false, true, false, true, true, true, true, false, true, true, true, true, true, false, true, true, true],
    f := [[], [], [], [{ f := { a := 47, cp := 1, j := 2, c := 4, twoK := 8 }, P := 47, k := 3 }], [], [{ f := { a := 7, cp := 47, j := 0, c := 47, twoK := 4 }, P := 47, k := 5 }], [], [], [], [], [{ f := { a := 47, cp := 1, j := 1, c := 2, twoK := 8 }, P := 47, k := 10 }], [], [], [], [], [], [], [{ f := { a := 3, cp := 47, j := 0, c := 47, twoK := 4 }, P := 47, k := 17 }], [], [], [], [], [{ f := { a := 47, cp := 3, j := 2, c := 12, twoK := 8 }, P := 47, k := 22 }], [], [], [], [], [], [], [], [{ f := { a := 47, cp := 3, j := 0, c := 3, twoK := 4 }, P := 47, k := 30 }], [], [{ f := { a := 3, cp := 47, j := 0, c := 47, twoK := 4 }, P := 47, k := 32 }], [], [], [], [], [{ f := { a := 47, cp := 1, j := 0, c := 1, twoK := 4 }, P := 47, k := 37 }], [], [], [], [], [], [{ f := { a := 47, cp := 3, j := 1, c := 6, twoK := 8 }, P := 47, k := 43 }], [], [], []] }

set_option maxRecDepth 400000 in
def rec11_32 : FaceRec :=
  { s := 7681,
    a := [false, true, false, false, false, false, false, true, true, true, true, false, true, true, true, true, true, true, true, false, true, false, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, true, false, true, false, true, true, true, true, false],
    f := [[{ f := { a := 47, cp := 21, j := 1, c := 42, twoK := 8 }, P := 47, k := 0 }], [], [{ f := { a := 47, cp := 7, j := 2, c := 28, twoK := 8 }, P := 47, k := 2 }], [{ f := { a := 47, cp := 21, j := 0, c := 21, twoK := 4 }, P := 47, k := 3 }], [{ f := { a := 47, cp := 7, j := 1, c := 14, twoK := 8 }, P := 47, k := 4 }], [{ f := { a := 47, cp := 7, j := 0, c := 7, twoK := 4 }, P := 47, k := 5 }], [{ f := { a := 3, cp := 47, j := 0, c := 47, twoK := 4 }, P := 47, k := 6 }], [], [], [], [], [{ f := { a := 47, cp := 3, j := 2, c := 12, twoK := 8 }, P := 47, k := 11 }], [], [], [], [], [], [], [], [{ f := { a := 47, cp := 3, j := 0, c := 3, twoK := 4 }, P := 47, k := 19 }], [], [{ f := { a := 3, cp := 47, j := 0, c := 47, twoK := 4 }, P := 47, k := 21 }], [], [], [], [], [{ f := { a := 47, cp := 1, j := 0, c := 1, twoK := 4 }, P := 47, k := 26 }], [], [], [], [], [], [{ f := { a := 47, cp := 3, j := 1, c := 6, twoK := 8 }, P := 47, k := 32 }], [], [], [], [], [], [], [{ f := { a := 47, cp := 1, j := 2, c := 4, twoK := 8 }, P := 47, k := 39 }], [], [{ f := { a := 7, cp := 47, j := 1, c := 94, twoK := 8 }, P := 47, k := 41 }], [], [], [], [], [{ f := { a := 47, cp := 1, j := 1, c := 2, twoK := 8 }, P := 47, k := 46 }]] }

set_option maxRecDepth 400000 in
def rec11_33 : FaceRec :=
  { s := 7921,
    a := [true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, true, false, true, false, true, true, true, true, false, true, true, true, true, true, true, false, true, true, true, true, false, true, true, true, true, true, true, true, false, true, false],
    f := [[], [], [], [], [{ f := { a := 47, cp := 1, j := 0, c := 1, twoK := 4 }, P := 47, k := 4 }], [], [], [], [], [], [{ f := { a := 47, cp := 3, j := 1, c := 6, twoK := 8 }, P := 47, k := 10 }], [], [], [], [], [], [], [{ f := { a := 47, cp := 1, j := 2, c := 4, twoK := 8 }, P := 47, k := 17 }], [], [{ f := { a := 7, cp := 47, j := 2, c := 188, twoK := 8 }, P := 47, k := 19 }], [], [], [], [], [{ f := { a := 47, cp := 1, j := 1, c := 2, twoK := 8 }, P := 47, k := 24 }], [], [], [], [], [], [], [{ f := { a := 3, cp := 47, j := 0, c := 47, twoK := 4 }, P := 47, k := 31 }], [], [], [], [], [{ f := { a := 47, cp := 3, j := 2, c := 12, twoK := 8 }, P := 47, k := 36 }], [], [], [], [], [], [], [], [{ f := { a := 47, cp := 3, j := 0, c := 3, twoK := 4 }, P := 47, k := 44 }], [], [{ f := { a := 3, cp := 47, j := 0, c := 47, twoK := 4 }, P := 47, k := 46 }]] }

set_option maxRecDepth 400000 in
def rec11_34 : FaceRec :=
  { s := 8089,
    a := [true, true, true, true, false, true, true, true, true, true, true, false, true, false, true, true, true, true, false, true, true, true, true, true, true, false, true, true, true, true, false, true, true, true, true, true, true, true, false, true, false, true, true, true, true, false, true],
    f := [[], [], [], [], [{ f := { a := 47, cp := 3, j := 1, c := 6, twoK := 8 }, P := 47, k := 4 }], [], [], [], [], [], [], [{ f := { a := 47, cp := 1, j := 2, c := 4, twoK := 8 }, P := 47, k := 11 }], [], [{ f := { a := 7, cp := 47, j := 2, c := 188, twoK := 8 }, P := 47, k := 13 }], [], [], [], [], [{ f := { a := 47, cp := 1, j := 1, c := 2, twoK := 8 }, P := 47, k := 18 }], [], [], [], [], [], [], [{ f := { a := 3, cp := 47, j := 0, c := 47, twoK := 4 }, P := 47, k := 25 }], [], [], [], [], [{ f := { a := 47, cp := 3, j := 2, c := 12, twoK := 8 }, P := 47, k := 30 }], [], [], [], [], [], [], [], [{ f := { a := 47, cp := 3, j := 0, c := 3, twoK := 4 }, P := 47, k := 38 }], [], [{ f := { a := 3, cp := 47, j := 0, c := 47, twoK := 4 }, P := 47, k := 40 }], [], [], [], [], [{ f := { a := 47, cp := 1, j := 0, c := 1, twoK := 4 }, P := 47, k := 45 }], []] }

set_option maxRecDepth 400000 in
def rec11_35 : FaceRec :=
  { s := 8761,
    a := [true, false, true, true, true, true, false, true, true, true, true, true, true, true, false, true, false, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, true, false, true, false, true, true, true, true, false, true, true, true, true, true],
    f := [[], [{ f := { a := 3, cp := 47, j := 0, c := 47, twoK := 4 }, P := 47, k := 1 }], [], [], [], [], [{ f := { a := 47, cp := 3, j := 2, c := 12, twoK := 8 }, P := 47, k := 6 }], [], [], [], [], [], [], [], [{ f := { a := 47, cp := 3, j := 0, c := 3, twoK := 4 }, P := 47, k := 14 }], [], [{ f := { a := 3, cp := 47, j := 0, c := 47, twoK := 4 }, P := 47, k := 16 }], [], [], [], [], [{ f := { a := 47, cp := 1, j := 0, c := 1, twoK := 4 }, P := 47, k := 21 }], [], [], [], [], [], [{ f := { a := 47, cp := 3, j := 1, c := 6, twoK := 8 }, P := 47, k := 27 }], [], [], [], [], [], [], [{ f := { a := 47, cp := 1, j := 2, c := 4, twoK := 8 }, P := 47, k := 34 }], [], [{ f := { a := 7, cp := 47, j := 2, c := 188, twoK := 8 }, P := 47, k := 36 }], [], [], [], [], [{ f := { a := 47, cp := 1, j := 1, c := 2, twoK := 8 }, P := 47, k := 41 }], [], [], [], [], []] }

/-- The thirty six records of the prime 47. -/
def data11 : List FaceRec :=
  [rec11_0, rec11_1, rec11_2, rec11_3, rec11_4, rec11_5, rec11_6, rec11_7, rec11_8, rec11_9, rec11_10, rec11_11, rec11_12, rec11_13, rec11_14, rec11_15, rec11_16, rec11_17, rec11_18, rec11_19, rec11_20, rec11_21, rec11_22, rec11_23, rec11_24, rec11_25, rec11_26, rec11_27, rec11_28, rec11_29, rec11_30, rec11_31, rec11_32, rec11_33, rec11_34, rec11_35]

/-- The modulus of stage 11: 9240 * 266186053068611. -/
def M11 : Nat := 9240 * 266186053068611

-- Every base class has a record.
set_option maxRecDepth 400000 in
theorem data11_classes : ∀ s ∈ residualClasses, ∃ e ∈ data11, e.s = s := by
  decide

-- Every residue that is not allowed stores a progression with period 47 and
-- offset the residue.
set_option maxRecDepth 400000 in
theorem data11_cells : ∀ e ∈ data11, ∀ t < 47, e.a.getD t false = false →
    ∃ g, g ∈ e.f.getD t ([] : List Nine.Stage4Data.Prog4) ∧ g.P = 47 ∧ g.k = t := by
  decide

-- The facts of every stored face progression.
set_option maxRecDepth 400000 in
theorem data11_facts : ∀ e ∈ data11, ∀ c ∈ e.f, ∀ g ∈ c, FaceFacts 47 e.s g := by
  decide

-- The tables hold 1307 allowed residues and the records store 385
-- face progressions.
set_option maxRecDepth 400000 in
theorem counts11 :
    (data11.flatMap (fun e => e.a)).count true = 1307 ∧
      (data11.flatMap (fun e => e.f.flatMap id)).length = 385 := by
  decide

/-- An integer is undecided after stage 11 when it is undecided after stage
    10 and the residue of its index modulo 47 is allowed. -/
def Residual11 (n : Nat) : Prop :=
  Residual10 n ∧ InFaceTables data11 47 M11 n = true

/-- The cover of stage 11. -/
theorem reduce11 (n : Nat) (hn : 2 ≤ n) (h : ¬ Residual11 n) : Solvable n :=
  face_stage Residual10 reduce10 47 266186053068611 M11 (by decide) (by decide) (by decide) (by decide)
    data11 data11_classes data11_cells data11_facts n hn h

/-- A least counterexample is undecided after stage 11. -/
theorem least11 (n : Nat) (hn : 2 ≤ n) (h : ¬ Solvable n) (_hmin : ∀ m, 2 ≤ m → m < n → Solvable m) :
    Residual11 n :=
  Classical.byContradiction (fun hc => h (reduce11 n hn hc))

#print axioms data11_classes
#print axioms data11_cells
#print axioms data11_facts
#print axioms counts11
#print axioms reduce11
#print axioms least11

end Nine.Stage11
