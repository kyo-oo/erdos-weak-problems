import Proofs.Stage13

/- Stage 14: the prime 61 by faces (Proofs/Faces.lean).

   The records store 188 face progressions and the tables hold 2008
   allowed residues modulo 61. An integer is undecided after stage 14 when it
   is undecided after stage 13 and the residue of its index modulo 61 is
   allowed for its base class. Every integer at least two that is not undecided
   after stage 14 is solvable, and a least counterexample is undecided after
   stage 14. Every statement is unconditional. -/
namespace Nine.Stage14
open Nine.Fractions Nine.Straus Nine.Cover Nine.Faces Nine.Stage4Data Nine.Stage13

-- The thirty six records of the prime 61.
set_option maxRecDepth 400000 in
def rec14_0 : FaceRec :=
  { s := 1,
    a := [true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true],
    f := [[], [], [], [], [], [], [{ f := { a := 183, cp := 1, j := 1, c := 2, twoK := 8 }, P := 61, k := 6 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 7, cp := 61, j := 0, c := 61, twoK := 4 }, P := 61, k := 21 }], [], [], [{ f := { a := 35, cp := 61, j := 0, c := 61, twoK := 4 }, P := 61, k := 24 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 7, cp := 61, j := 0, c := 61, twoK := 4 }, P := 61, k := 46 }], [], [], [], [], [], [], [], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec14_1 : FaceRec :=
  { s := 169,
    a := [true, true, true, true, true, true, false, true, true, true, true, false, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, false, false, true, true],
    f := [[], [], [], [], [], [], [{ f := { a := 671, cp := 21, j := 0, c := 21, twoK := 4 }, P := 61, k := 6 }], [], [], [], [], [{ f := { a := 7, cp := 61, j := 0, c := 61, twoK := 4 }, P := 61, k := 11 }], [], [], [], [], [], [], [], [], [{ f := { a := 183, cp := 11, j := 0, c := 11, twoK := 4 }, P := 61, k := 20 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 7, cp := 61, j := 0, c := 61, twoK := 4 }, P := 61, k := 36 }], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 183, cp := 11, j := 2, c := 44, twoK := 8 }, P := 61, k := 47 }], [], [], [], [], [], [], [], [], [], [{ f := { a := 183, cp := 1, j := 1, c := 2, twoK := 8 }, P := 61, k := 57 }], [{ f := { a := 671, cp := 5, j := 1, c := 10, twoK := 8 }, P := 61, k := 58 }], [], []] }

set_option maxRecDepth 400000 in
def rec14_2 : FaceRec :=
  { s := 289,
    a := [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, false, true, true, true, true, true, true, true, true, false, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true],
    f := [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 183, cp := 1, j := 1, c := 2, twoK := 8 }, P := 61, k := 15 }], [], [{ f := { a := 11, cp := 915, j := 0, c := 915, twoK := 4 }, P := 61, k := 17 }], [], [], [], [], [], [], [], [], [{ f := { a := 55, cp := 61, j := 2, c := 244, twoK := 8 }, P := 61, k := 26 }], [], [], [], [{ f := { a := 7, cp := 61, j := 1, c := 122, twoK := 8 }, P := 61, k := 30 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 7, cp := 61, j := 1, c := 122, twoK := 8 }, P := 61, k := 55 }], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec14_3 : FaceRec :=
  { s := 361,
    a := [true, true, false, true, false, true, true, true, true, true, true, true, true, false, true, true, true, false, true, true, false, true, true, true, true, true, false, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true],
    f := [[], [], [{ f := { a := 183, cp := 1, j := 1, c := 2, twoK := 8 }, P := 61, k := 2 }], [], [{ f := { a := 11, cp := 61, j := 0, c := 61, twoK := 4 }, P := 61, k := 4 }], [], [], [], [], [], [], [], [], [{ f := { a := 55, cp := 61, j := 0, c := 61, twoK := 4 }, P := 61, k := 13 }], [], [], [], [{ f := { a := 7, cp := 61, j := 2, c := 244, twoK := 8 }, P := 61, k := 17 }], [], [], [{ f := { a := 35, cp := 671, j := 0, c := 671, twoK := 4 }, P := 61, k := 20 }], [], [], [], [], [], [{ f := { a := 915, cp := 11, j := 0, c := 11, twoK := 4 }, P := 61, k := 26 }], [], [], [], [], [], [], [{ f := { a := 671, cp := 3, j := 1, c := 6, twoK := 8 }, P := 61, k := 33 }], [], [], [], [], [], [], [], [], [{ f := { a := 7, cp := 61, j := 2, c := 244, twoK := 8 }, P := 61, k := 42 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec14_4 : FaceRec :=
  { s := 529,
    a := [true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, false, true, true, true, true, true],
    f := [[], [], [], [], [], [], [], [{ f := { a := 7, cp := 61, j := 2, c := 244, twoK := 8 }, P := 61, k := 7 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 671, cp := 15, j := 1, c := 30, twoK := 8 }, P := 61, k := 26 }], [], [], [], [], [], [{ f := { a := 7, cp := 61, j := 2, c := 244, twoK := 8 }, P := 61, k := 32 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 183, cp := 1, j := 1, c := 2, twoK := 8 }, P := 61, k := 53 }], [], [{ f := { a := 11, cp := 305, j := 0, c := 305, twoK := 4 }, P := 61, k := 55 }], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec14_5 : FaceRec :=
  { s := 841,
    a := [true, true, true, true, true, true, true, true, true, true, false, true, false, true, true, true, true, false, true, false, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true],
    f := [[], [], [], [], [], [], [], [], [], [], [{ f := { a := 671, cp := 7, j := 0, c := 7, twoK := 4 }, P := 61, k := 10 }], [], [{ f := { a := 671, cp := 21, j := 2, c := 84, twoK := 8 }, P := 61, k := 12 }], [], [], [], [], [{ f := { a := 183, cp := 1, j := 1, c := 2, twoK := 8 }, P := 61, k := 17 }], [], [{ f := { a := 11, cp := 183, j := 0, c := 183, twoK := 4 }, P := 61, k := 19 }], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 7, cp := 61, j := 0, c := 61, twoK := 4 }, P := 61, k := 32 }], [], [], [{ f := { a := 35, cp := 61, j := 0, c := 61, twoK := 4 }, P := 61, k := 35 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 7, cp := 61, j := 0, c := 61, twoK := 4 }, P := 61, k := 57 }], [], [], []] }

set_option maxRecDepth 400000 in
def rec14_6 : FaceRec :=
  { s := 961,
    a := [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, false],
    f := [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 7, cp := 61, j := 1, c := 122, twoK := 8 }, P := 61, k := 15 }], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 183, cp := 11, j := 2, c := 44, twoK := 8 }, P := 61, k := 26 }], [], [], [], [], [], [], [], [], [], [{ f := { a := 183, cp := 1, j := 1, c := 2, twoK := 8 }, P := 61, k := 36 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 7, cp := 61, j := 1, c := 122, twoK := 8 }, P := 61, k := 51 }], [], [], [], [], [], [], [], [], [{ f := { a := 183, cp := 11, j := 0, c := 11, twoK := 4 }, P := 61, k := 60 }]] }

set_option maxRecDepth 400000 in
def rec14_7 : FaceRec :=
  { s := 1201,
    a := [true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true],
    f := [[], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 183, cp := 1, j := 1, c := 2, twoK := 8 }, P := 61, k := 13 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 7, cp := 61, j := 2, c := 244, twoK := 8 }, P := 61, k := 28 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 2135, cp := 3, j := 1, c := 6, twoK := 8 }, P := 61, k := 44 }], [], [], [], [], [], [], [], [], [{ f := { a := 7, cp := 61, j := 2, c := 244, twoK := 8 }, P := 61, k := 53 }], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec14_8 : FaceRec :=
  { s := 1369,
    a := [true, true, true, false, true, false, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true],
    f := [[], [], [], [{ f := { a := 183, cp := 1, j := 1, c := 2, twoK := 8 }, P := 61, k := 3 }], [], [{ f := { a := 11, cp := 183, j := 0, c := 183, twoK := 4 }, P := 61, k := 5 }], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 7, cp := 61, j := 2, c := 244, twoK := 8 }, P := 61, k := 18 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 7, cp := 61, j := 2, c := 244, twoK := 8 }, P := 61, k := 43 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec14_9 : FaceRec :=
  { s := 1681,
    a := [true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, false, true, false, true, true, true, true, true, true, true, true, false, true, true, true, false, true, true, false, true, true, true, true, true, false, true, true, true, true, true, true, false, true],
    f := [[], [], [], [], [], [], [], [{ f := { a := 7, cp := 61, j := 0, c := 61, twoK := 4 }, P := 61, k := 7 }], [], [], [], [], [], [], [], [], [{ f := { a := 671, cp := 7, j := 2, c := 28, twoK := 8 }, P := 61, k := 16 }], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 183, cp := 1, j := 1, c := 2, twoK := 8 }, P := 61, k := 28 }], [], [{ f := { a := 11, cp := 61, j := 0, c := 61, twoK := 4 }, P := 61, k := 30 }], [], [], [], [], [], [], [], [], [{ f := { a := 55, cp := 61, j := 0, c := 61, twoK := 4 }, P := 61, k := 39 }], [], [], [], [{ f := { a := 7, cp := 61, j := 0, c := 61, twoK := 4 }, P := 61, k := 43 }], [], [], [{ f := { a := 35, cp := 61, j := 0, c := 61, twoK := 4 }, P := 61, k := 46 }], [], [], [], [], [], [{ f := { a := 915, cp := 11, j := 0, c := 11, twoK := 4 }, P := 61, k := 52 }], [], [], [], [], [], [], [{ f := { a := 671, cp := 3, j := 1, c := 6, twoK := 8 }, P := 61, k := 59 }], []] }

set_option maxRecDepth 400000 in
def rec14_10 : FaceRec :=
  { s := 1849,
    a := [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, false, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, false, true, true],
    f := [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 183, cp := 1, j := 1, c := 2, twoK := 8 }, P := 61, k := 18 }], [], [{ f := { a := 11, cp := 305, j := 0, c := 305, twoK := 4 }, P := 61, k := 20 }], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 7, cp := 61, j := 0, c := 61, twoK := 4 }, P := 61, k := 33 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 671, cp := 15, j := 1, c := 30, twoK := 8 }, P := 61, k := 52 }], [], [], [], [], [], [{ f := { a := 7, cp := 61, j := 0, c := 61, twoK := 4 }, P := 61, k := 58 }], [], []] }

set_option maxRecDepth 400000 in
def rec14_11 : FaceRec :=
  { s := 2041,
    a := [true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true],
    f := [[], [], [], [{ f := { a := 7, cp := 61, j := 2, c := 244, twoK := 8 }, P := 61, k := 3 }], [], [], [], [], [], [{ f := { a := 671, cp := 1, j := 2, c := 4, twoK := 8 }, P := 61, k := 9 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 183, cp := 1, j := 1, c := 2, twoK := 8 }, P := 61, k := 24 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 7, cp := 61, j := 2, c := 244, twoK := 8 }, P := 61, k := 39 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 2135, cp := 3, j := 1, c := 6, twoK := 8 }, P := 61, k := 55 }], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec14_12 : FaceRec :=
  { s := 2209,
    a := [true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, false, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true],
    f := [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 183, cp := 1, j := 1, c := 2, twoK := 8 }, P := 61, k := 14 }], [], [{ f := { a := 11, cp := 61, j := 0, c := 61, twoK := 4 }, P := 61, k := 16 }], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 7, cp := 61, j := 2, c := 244, twoK := 8 }, P := 61, k := 29 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 671, cp := 3, j := 1, c := 6, twoK := 8 }, P := 61, k := 45 }], [], [], [], [], [], [], [], [], [{ f := { a := 7, cp := 61, j := 2, c := 244, twoK := 8 }, P := 61, k := 54 }], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec14_13 : FaceRec :=
  { s := 2521,
    a := [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, false, true, true, true],
    f := [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 7, cp := 61, j := 0, c := 61, twoK := 4 }, P := 61, k := 18 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 183, cp := 1, j := 1, c := 2, twoK := 8 }, P := 61, k := 39 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 7, cp := 61, j := 0, c := 61, twoK := 4 }, P := 61, k := 54 }], [], [], [{ f := { a := 35, cp := 61, j := 0, c := 61, twoK := 4 }, P := 61, k := 57 }], [], [], []] }

set_option maxRecDepth 400000 in
def rec14_14 : FaceRec :=
  { s := 2641,
    a := [true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true],
    f := [[], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 7, cp := 61, j := 1, c := 122, twoK := 8 }, P := 61, k := 12 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 7, cp := 61, j := 1, c := 122, twoK := 8 }, P := 61, k := 37 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 183, cp := 1, j := 1, c := 2, twoK := 8 }, P := 61, k := 58 }], [], []] }

set_option maxRecDepth 400000 in
def rec14_15 : FaceRec :=
  { s := 2689,
    a := [true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, false, true, true, true, true, false, true, false, true, true, true, true, true, true, true, true, false, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true],
    f := [[], [], [], [], [], [], [], [], [{ f := { a := 7, cp := 61, j := 0, c := 61, twoK := 4 }, P := 61, k := 8 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 671, cp := 7, j := 0, c := 7, twoK := 4 }, P := 61, k := 22 }], [], [{ f := { a := 671, cp := 21, j := 2, c := 84, twoK := 8 }, P := 61, k := 24 }], [], [], [], [], [{ f := { a := 183, cp := 1, j := 1, c := 2, twoK := 8 }, P := 61, k := 29 }], [], [{ f := { a := 11, cp := 183, j := 0, c := 183, twoK := 4 }, P := 61, k := 31 }], [], [], [], [], [], [], [], [], [{ f := { a := 55, cp := 427, j := 1, c := 854, twoK := 8 }, P := 61, k := 40 }], [], [], [], [{ f := { a := 7, cp := 61, j := 0, c := 61, twoK := 4 }, P := 61, k := 44 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec14_16 : FaceRec :=
  { s := 2809,
    a := [true, true, false, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, false, false, true, true, true, true, true, true, true, true, true, true, true],
    f := [[], [], [{ f := { a := 7, cp := 61, j := 1, c := 122, twoK := 8 }, P := 61, k := 2 }], [], [], [], [], [], [], [], [], [{ f := { a := 183, cp := 11, j := 0, c := 11, twoK := 4 }, P := 61, k := 11 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 7, cp := 61, j := 1, c := 122, twoK := 8 }, P := 61, k := 27 }], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 183, cp := 11, j := 2, c := 44, twoK := 8 }, P := 61, k := 38 }], [], [], [], [], [], [], [], [], [], [{ f := { a := 183, cp := 1, j := 1, c := 2, twoK := 8 }, P := 61, k := 48 }], [{ f := { a := 671, cp := 5, j := 1, c := 10, twoK := 8 }, P := 61, k := 49 }], [], [], [], [], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec14_17 : FaceRec :=
  { s := 3361,
    a := [true, true, true, true, false, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true],
    f := [[], [], [], [], [{ f := { a := 7, cp := 61, j := 0, c := 61, twoK := 4 }, P := 61, k := 4 }], [], [], [{ f := { a := 35, cp := 61, j := 0, c := 61, twoK := 4 }, P := 61, k := 7 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 7, cp := 61, j := 0, c := 61, twoK := 4 }, P := 61, k := 29 }], [], [], [], [], [], [{ f := { a := 671, cp := 1, j := 2, c := 4, twoK := 8 }, P := 61, k := 35 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 183, cp := 1, j := 1, c := 2, twoK := 8 }, P := 61, k := 50 }], [], [], [], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec14_18 : FaceRec :=
  { s := 3481,
    a := [true, true, true, true, true, true, true, true, false, true, false, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true],
    f := [[], [], [], [], [], [], [], [], [{ f := { a := 183, cp := 1, j := 1, c := 2, twoK := 8 }, P := 61, k := 8 }], [], [{ f := { a := 11, cp := 183, j := 0, c := 183, twoK := 4 }, P := 61, k := 10 }], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 7, cp := 61, j := 1, c := 122, twoK := 8 }, P := 61, k := 23 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 7, cp := 61, j := 1, c := 122, twoK := 8 }, P := 61, k := 48 }], [], [], [], [], [], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec14_19 : FaceRec :=
  { s := 3529,
    a := [true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, false, true, false, true, true, true, true, true, true, true, true, true, false, true, false, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true],
    f := [[], [], [], [], [], [], [], [], [], [], [{ f := { a := 671, cp := 3, j := 1, c := 6, twoK := 8 }, P := 61, k := 10 }], [], [], [], [], [], [], [], [], [{ f := { a := 7, cp := 61, j := 0, c := 61, twoK := 4 }, P := 61, k := 19 }], [], [], [], [], [], [], [], [], [{ f := { a := 671, cp := 7, j := 2, c := 28, twoK := 8 }, P := 61, k := 28 }], [], [{ f := { a := 671, cp := 105, j := 0, c := 105, twoK := 4 }, P := 61, k := 30 }], [], [], [], [], [], [], [], [], [], [{ f := { a := 183, cp := 1, j := 1, c := 2, twoK := 8 }, P := 61, k := 40 }], [], [{ f := { a := 11, cp := 61, j := 0, c := 61, twoK := 4 }, P := 61, k := 42 }], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 7, cp := 61, j := 0, c := 61, twoK := 4 }, P := 61, k := 55 }], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec14_20 : FaceRec :=
  { s := 3721,
    a := [false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true],
    f := [[{ f := { a := 7, cp := 61, j := 2, c := 244, twoK := 8 }, P := 61, k := 0 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 2135, cp := 3, j := 1, c := 6, twoK := 8 }, P := 61, k := 16 }], [], [], [], [], [], [], [], [], [{ f := { a := 7, cp := 61, j := 2, c := 244, twoK := 8 }, P := 61, k := 25 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 183, cp := 1, j := 1, c := 2, twoK := 8 }, P := 61, k := 46 }], [], [], [], [], [], [], [], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec14_21 : FaceRec :=
  { s := 4321,
    a := [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, false, true, true, true, true, true, true, true, true, false, true, true, true, false, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, false, true],
    f := [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 183, cp := 1, j := 1, c := 2, twoK := 8 }, P := 61, k := 19 }], [], [{ f := { a := 11, cp := 61, j := 0, c := 61, twoK := 4 }, P := 61, k := 21 }], [], [], [], [], [], [], [], [], [{ f := { a := 55, cp := 61, j := 0, c := 61, twoK := 4 }, P := 61, k := 30 }], [], [], [], [{ f := { a := 7, cp := 61, j := 1, c := 122, twoK := 8 }, P := 61, k := 34 }], [], [], [], [], [], [], [], [], [{ f := { a := 915, cp := 11, j := 0, c := 11, twoK := 4 }, P := 61, k := 43 }], [], [], [], [], [], [], [{ f := { a := 671, cp := 3, j := 1, c := 6, twoK := 8 }, P := 61, k := 50 }], [], [], [], [], [], [], [], [], [{ f := { a := 7, cp := 61, j := 1, c := 122, twoK := 8 }, P := 61, k := 59 }], []] }

set_option maxRecDepth 400000 in
def rec14_22 : FaceRec :=
  { s := 4489,
    a := [true, true, true, true, true, true, true, true, true, false, true, false, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true],
    f := [[], [], [], [], [], [], [], [], [], [{ f := { a := 183, cp := 1, j := 1, c := 2, twoK := 8 }, P := 61, k := 9 }], [], [{ f := { a := 11, cp := 305, j := 0, c := 305, twoK := 4 }, P := 61, k := 11 }], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 7, cp := 61, j := 1, c := 122, twoK := 8 }, P := 61, k := 24 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 671, cp := 15, j := 1, c := 30, twoK := 8 }, P := 61, k := 43 }], [], [], [], [], [], [{ f := { a := 7, cp := 61, j := 1, c := 122, twoK := 8 }, P := 61, k := 49 }], [], [], [], [], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec14_23 : FaceRec :=
  { s := 5041,
    a := [true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true],
    f := [[], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 183, cp := 1, j := 1, c := 2, twoK := 8 }, P := 61, k := 11 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 7, cp := 61, j := 0, c := 61, twoK := 4 }, P := 61, k := 26 }], [], [], [{ f := { a := 35, cp := 61, j := 0, c := 61, twoK := 4 }, P := 61, k := 29 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 7, cp := 61, j := 0, c := 61, twoK := 4 }, P := 61, k := 51 }], [], [], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec14_24 : FaceRec :=
  { s := 5161,
    a := [true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true],
    f := [[], [], [], [], [], [], [], [], [], [{ f := { a := 7, cp := 61, j := 1, c := 122, twoK := 8 }, P := 61, k := 9 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 183, cp := 1, j := 1, c := 2, twoK := 8 }, P := 61, k := 30 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 7, cp := 61, j := 1, c := 122, twoK := 8 }, P := 61, k := 45 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec14_25 : FaceRec :=
  { s := 5329,
    a := [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, false, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false],
    f := [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 183, cp := 1, j := 1, c := 2, twoK := 8 }, P := 61, k := 20 }], [], [{ f := { a := 11, cp := 183, j := 0, c := 183, twoK := 4 }, P := 61, k := 22 }], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 7, cp := 61, j := 1, c := 122, twoK := 8 }, P := 61, k := 35 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 7, cp := 61, j := 1, c := 122, twoK := 8 }, P := 61, k := 60 }]] }

set_option maxRecDepth 400000 in
def rec14_26 : FaceRec :=
  { s := 5569,
    a := [true, true, true, true, true, true, true, true, false, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, false],
    f := [[], [], [], [], [], [], [], [], [{ f := { a := 55, cp := 61, j := 2, c := 244, twoK := 8 }, P := 61, k := 8 }], [], [], [], [{ f := { a := 7, cp := 61, j := 2, c := 244, twoK := 8 }, P := 61, k := 12 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 7, cp := 61, j := 2, c := 244, twoK := 8 }, P := 61, k := 37 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 183, cp := 1, j := 1, c := 2, twoK := 8 }, P := 61, k := 58 }], [], [{ f := { a := 11, cp := 915, j := 0, c := 915, twoK := 4 }, P := 61, k := 60 }]] }

set_option maxRecDepth 400000 in
def rec14_27 : FaceRec :=
  { s := 6001,
    a := [true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true],
    f := [[], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 7, cp := 61, j := 1, c := 122, twoK := 8 }, P := 61, k := 20 }], [], [], [], [], [], [{ f := { a := 671, cp := 1, j := 2, c := 4, twoK := 8 }, P := 61, k := 26 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 183, cp := 1, j := 1, c := 2, twoK := 8 }, P := 61, k := 41 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 7, cp := 61, j := 1, c := 122, twoK := 8 }, P := 61, k := 56 }], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec14_28 : FaceRec :=
  { s := 6169,
    a := [true, false, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, false, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true],
    f := [[], [{ f := { a := 671, cp := 3, j := 1, c := 6, twoK := 8 }, P := 61, k := 1 }], [], [], [], [], [], [], [], [], [{ f := { a := 7, cp := 61, j := 1, c := 122, twoK := 8 }, P := 61, k := 10 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 183, cp := 1, j := 1, c := 2, twoK := 8 }, P := 61, k := 31 }], [], [{ f := { a := 11, cp := 61, j := 0, c := 61, twoK := 4 }, P := 61, k := 33 }], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 7, cp := 61, j := 1, c := 122, twoK := 8 }, P := 61, k := 46 }], [], [], [], [], [], [], [], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec14_29 : FaceRec :=
  { s := 6241,
    a := [true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, false, true, true],
    f := [[], [], [], [], [], [], [], [], [{ f := { a := 183, cp := 11, j := 2, c := 44, twoK := 8 }, P := 61, k := 8 }], [], [], [], [], [], [], [], [], [], [{ f := { a := 183, cp := 1, j := 1, c := 2, twoK := 8 }, P := 61, k := 18 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 7, cp := 61, j := 2, c := 244, twoK := 8 }, P := 61, k := 33 }], [], [], [], [], [], [], [], [], [{ f := { a := 183, cp := 11, j := 0, c := 11, twoK := 4 }, P := 61, k := 42 }], [], [], [], [], [], [], [{ f := { a := 2135, cp := 3, j := 1, c := 6, twoK := 8 }, P := 61, k := 49 }], [], [], [], [], [], [], [], [], [{ f := { a := 7, cp := 61, j := 2, c := 244, twoK := 8 }, P := 61, k := 58 }], [], []] }

set_option maxRecDepth 400000 in
def rec14_30 : FaceRec :=
  { s := 6889,
    a := [true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, false, true, true, true, true, true, true, true, true, false, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, false],
    f := [[], [], [{ f := { a := 7, cp := 61, j := 0, c := 61, twoK := 4 }, P := 61, k := 2 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 183, cp := 1, j := 1, c := 2, twoK := 8 }, P := 61, k := 23 }], [], [{ f := { a := 11, cp := 915, j := 0, c := 915, twoK := 4 }, P := 61, k := 25 }], [], [], [], [], [], [], [], [], [{ f := { a := 55, cp := 61, j := 2, c := 244, twoK := 8 }, P := 61, k := 34 }], [], [], [], [{ f := { a := 7, cp := 61, j := 0, c := 61, twoK := 4 }, P := 61, k := 38 }], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 671, cp := 35, j := 0, c := 35, twoK := 4 }, P := 61, k := 50 }], [], [], [], [], [], [], [], [], [], [{ f := { a := 671, cp := 105, j := 2, c := 420, twoK := 8 }, P := 61, k := 60 }]] }

set_option maxRecDepth 400000 in
def rec14_31 : FaceRec :=
  { s := 7561,
    a := [true, false, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, false, true, true, true, true, false, true],
    f := [[], [{ f := { a := 35, cp := 61, j := 0, c := 61, twoK := 4 }, P := 61, k := 1 }], [], [], [], [], [], [{ f := { a := 183, cp := 11, j := 0, c := 11, twoK := 4 }, P := 61, k := 7 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 7, cp := 61, j := 0, c := 61, twoK := 4 }, P := 61, k := 23 }], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 183, cp := 11, j := 2, c := 44, twoK := 8 }, P := 61, k := 34 }], [], [], [], [], [], [], [], [], [], [{ f := { a := 183, cp := 1, j := 1, c := 2, twoK := 8 }, P := 61, k := 44 }], [], [], [], [], [], [], [], [], [], [{ f := { a := 671, cp := 21, j := 0, c := 21, twoK := 4 }, P := 61, k := 54 }], [], [], [], [], [{ f := { a := 7, cp := 61, j := 0, c := 61, twoK := 4 }, P := 61, k := 59 }], []] }

set_option maxRecDepth 400000 in
def rec14_32 : FaceRec :=
  { s := 7681,
    a := [true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true],
    f := [[], [], [{ f := { a := 183, cp := 1, j := 1, c := 2, twoK := 8 }, P := 61, k := 2 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 7, cp := 61, j := 1, c := 122, twoK := 8 }, P := 61, k := 17 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 7, cp := 61, j := 1, c := 122, twoK := 8 }, P := 61, k := 42 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec14_33 : FaceRec :=
  { s := 7921,
    a := [true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true],
    f := [[], [], [], [], [], [], [], [], [], [], [{ f := { a := 2135, cp := 3, j := 1, c := 6, twoK := 8 }, P := 61, k := 10 }], [], [], [], [], [], [], [], [], [{ f := { a := 7, cp := 61, j := 2, c := 244, twoK := 8 }, P := 61, k := 19 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 183, cp := 1, j := 1, c := 2, twoK := 8 }, P := 61, k := 40 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 7, cp := 61, j := 2, c := 244, twoK := 8 }, P := 61, k := 55 }], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec14_34 : FaceRec :=
  { s := 8089,
    a := [true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, false, false, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true],
    f := [[], [], [], [], [], [], [], [], [], [{ f := { a := 7, cp := 61, j := 2, c := 244, twoK := 8 }, P := 61, k := 9 }], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 183, cp := 11, j := 2, c := 44, twoK := 8 }, P := 61, k := 20 }], [], [], [], [], [], [], [], [], [], [{ f := { a := 183, cp := 1, j := 1, c := 2, twoK := 8 }, P := 61, k := 30 }], [{ f := { a := 671, cp := 5, j := 1, c := 10, twoK := 8 }, P := 61, k := 31 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 7, cp := 61, j := 2, c := 244, twoK := 8 }, P := 61, k := 45 }], [], [], [], [], [], [], [], [], [{ f := { a := 183, cp := 11, j := 0, c := 11, twoK := 4 }, P := 61, k := 54 }], [], [], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec14_35 : FaceRec :=
  { s := 8761,
    a := [true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, false, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, true, false, true, false, true, true, true, true, true, true, true],
    f := [[], [], [], [], [], [{ f := { a := 7, cp := 61, j := 2, c := 244, twoK := 8 }, P := 61, k := 5 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 2135, cp := 3, j := 1, c := 6, twoK := 8 }, P := 61, k := 21 }], [], [], [], [], [], [], [], [], [{ f := { a := 7, cp := 61, j := 2, c := 244, twoK := 8 }, P := 61, k := 30 }], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [{ f := { a := 183, cp := 1, j := 1, c := 2, twoK := 8 }, P := 61, k := 51 }], [], [{ f := { a := 11, cp := 183, j := 0, c := 183, twoK := 4 }, P := 61, k := 53 }], [], [], [], [], [], [], []] }

/-- The thirty six records of the prime 61. -/
def data14 : List FaceRec :=
  [rec14_0, rec14_1, rec14_2, rec14_3, rec14_4, rec14_5, rec14_6, rec14_7, rec14_8, rec14_9, rec14_10, rec14_11, rec14_12, rec14_13, rec14_14, rec14_15, rec14_16, rec14_17, rec14_18, rec14_19, rec14_20, rec14_21, rec14_22, rec14_23, rec14_24, rec14_25, rec14_26, rec14_27, rec14_28, rec14_29, rec14_30, rec14_31, rec14_32, rec14_33, rec14_34, rec14_35]

/-- The modulus of stage 14: 9240 * 50774191064678342417. -/
def M14 : Nat := 9240 * 50774191064678342417

-- Every base class has a record.
set_option maxRecDepth 400000 in
theorem data14_classes : ∀ s ∈ residualClasses, ∃ e ∈ data14, e.s = s := by
  decide

-- Every residue that is not allowed stores a progression with period 61 and
-- offset the residue.
set_option maxRecDepth 400000 in
theorem data14_cells : ∀ e ∈ data14, ∀ t < 61, e.a.getD t false = false →
    ∃ g, g ∈ e.f.getD t ([] : List Nine.Stage4Data.Prog4) ∧ g.P = 61 ∧ g.k = t := by
  decide

-- The facts of every stored face progression.
set_option maxRecDepth 400000 in
theorem data14_facts : ∀ e ∈ data14, ∀ c ∈ e.f, ∀ g ∈ c, FaceFacts 61 e.s g := by
  decide

-- The tables hold 2008 allowed residues and the records store 188
-- face progressions.
set_option maxRecDepth 400000 in
theorem counts14 :
    (data14.flatMap (fun e => e.a)).count true = 2008 ∧
      (data14.flatMap (fun e => e.f.flatMap id)).length = 188 := by
  decide

/-- An integer is undecided after stage 14 when it is undecided after stage
    13 and the residue of its index modulo 61 is allowed. -/
def Residual14 (n : Nat) : Prop :=
  Residual13 n ∧ InFaceTables data14 61 M14 n = true

/-- The cover of stage 14. -/
theorem reduce14 (n : Nat) (hn : 2 ≤ n) (h : ¬ Residual14 n) : Solvable n :=
  face_stage Residual13 reduce13 61 50774191064678342417 M14 (by decide) (by decide) (by decide) (by decide)
    data14 data14_classes data14_cells data14_facts n hn h

/-- A least counterexample is undecided after stage 14. -/
theorem least14 (n : Nat) (hn : 2 ≤ n) (h : ¬ Solvable n) (_hmin : ∀ m, 2 ≤ m → m < n → Solvable m) :
    Residual14 n :=
  Classical.byContradiction (fun hc => h (reduce14 n hn hc))

#print axioms data14_classes
#print axioms data14_cells
#print axioms data14_facts
#print axioms counts14
#print axioms reduce14
#print axioms least14

end Nine.Stage14
