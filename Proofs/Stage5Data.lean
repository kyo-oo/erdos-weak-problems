import Proofs.Faces

/- Fifth stage, data: the faces and the allowed residues for the prime 23.

   The fourth stage leaves undecided the integers whose index has all three
   residues allowed (Proofs/Stage4.lean). The fifth stage adds the prime 23
   by faces in its direction (Proofs/Faces.lean): for every base class, a
   Boolean table of the allowed residues modulo 23 and the face progression
   of every residue that is not allowed. A face progression is a family
   whose moduli divide 9240 * 23 and whose certificate holds at the index of
   its residue; it then holds at every index of that residue.

   The records store 299 face progressions and the tables hold 529
   allowed residues. -/

namespace Nine.Stage5Data
open Nine.Cover Nine.Faces Nine.Stage4Data

-- The thirty six records.
set_option maxRecDepth 400000 in
def rec5_0 : FaceRec :=
  { s := 1,
    a := [true, true, true, true, false, true, false, true, false, true, true, true, false, false, true, true, false, true, true, true, false, true, false],
    f := [[], [], [], [], [{ f := { a := 3, cp := 23, j := 0, c := 23, twoK := 4 }, P := 23, k := 4 }], [], [{ f := { a := 23, cp := 3, j := 0, c := 3, twoK := 4 }, P := 23, k := 6 }], [], [{ f := { a := 23, cp := 3, j := 1, c := 6, twoK := 8 }, P := 23, k := 8 }], [], [], [], [{ f := { a := 23, cp := 3, j := 2, c := 12, twoK := 8 }, P := 23, k := 12 }], [{ f := { a := 23, cp := 1, j := 1, c := 2, twoK := 8 }, P := 23, k := 13 }], [], [], [{ f := { a := 3, cp := 23, j := 0, c := 23, twoK := 4 }, P := 23, k := 16 }], [], [], [], [{ f := { a := 23, cp := 1, j := 0, c := 1, twoK := 4 }, P := 23, k := 20 }], [], [{ f := { a := 23, cp := 1, j := 2, c := 4, twoK := 8 }, P := 23, k := 22 }]] }

set_option maxRecDepth 400000 in
def rec5_1 : FaceRec :=
  { s := 169,
    a := [true, true, false, true, false, true, true, true, true, false, true, false, true, false, true, true, true, false, false, true, true, false, true],
    f := [[], [], [{ f := { a := 23, cp := 1, j := 0, c := 1, twoK := 4 }, P := 23, k := 2 }], [], [{ f := { a := 23, cp := 1, j := 2, c := 4, twoK := 8 }, P := 23, k := 4 }], [], [], [], [], [{ f := { a := 3, cp := 23, j := 0, c := 23, twoK := 4 }, P := 23, k := 9 }], [], [{ f := { a := 23, cp := 3, j := 0, c := 3, twoK := 4 }, P := 23, k := 11 }], [], [{ f := { a := 23, cp := 3, j := 1, c := 6, twoK := 8 }, P := 23, k := 13 }], [], [], [], [{ f := { a := 23, cp := 3, j := 2, c := 12, twoK := 8 }, P := 23, k := 17 }], [{ f := { a := 23, cp := 1, j := 1, c := 2, twoK := 8 }, P := 23, k := 18 }], [], [], [{ f := { a := 3, cp := 23, j := 0, c := 23, twoK := 4 }, P := 23, k := 21 }], []] }

set_option maxRecDepth 400000 in
def rec5_2 : FaceRec :=
  { s := 289,
    a := [true, false, true, true, true, true, false, true, false, true, false, true, true, true, false, false, true, true, false, true, true, true, false],
    f := [[], [{ f := { a := 23, cp := 1, j := 2, c := 4, twoK := 8 }, P := 23, k := 1 }], [], [], [], [], [{ f := { a := 3, cp := 23, j := 0, c := 23, twoK := 4 }, P := 23, k := 6 }], [], [{ f := { a := 23, cp := 3, j := 0, c := 3, twoK := 4 }, P := 23, k := 8 }], [], [{ f := { a := 23, cp := 3, j := 1, c := 6, twoK := 8 }, P := 23, k := 10 }], [], [], [], [{ f := { a := 23, cp := 3, j := 2, c := 12, twoK := 8 }, P := 23, k := 14 }], [{ f := { a := 23, cp := 1, j := 1, c := 2, twoK := 8 }, P := 23, k := 15 }], [], [], [{ f := { a := 3, cp := 23, j := 0, c := 23, twoK := 4 }, P := 23, k := 18 }], [], [], [], [{ f := { a := 23, cp := 1, j := 0, c := 1, twoK := 4 }, P := 23, k := 22 }]] }

set_option maxRecDepth 400000 in
def rec5_3 : FaceRec :=
  { s := 361,
    a := [true, true, true, false, false, true, true, false, true, true, true, false, true, false, true, true, true, true, false, true, false, true, false],
    f := [[], [], [], [{ f := { a := 23, cp := 3, j := 2, c := 12, twoK := 8 }, P := 23, k := 3 }], [{ f := { a := 23, cp := 1, j := 1, c := 2, twoK := 8 }, P := 23, k := 4 }], [], [], [{ f := { a := 3, cp := 23, j := 0, c := 23, twoK := 4 }, P := 23, k := 7 }], [], [], [], [{ f := { a := 23, cp := 1, j := 0, c := 1, twoK := 4 }, P := 23, k := 11 }], [], [{ f := { a := 23, cp := 1, j := 2, c := 4, twoK := 8 }, P := 23, k := 13 }], [], [], [], [], [{ f := { a := 3, cp := 23, j := 0, c := 23, twoK := 4 }, P := 23, k := 18 }], [], [{ f := { a := 23, cp := 3, j := 0, c := 3, twoK := 4 }, P := 23, k := 20 }], [], [{ f := { a := 23, cp := 3, j := 1, c := 6, twoK := 8 }, P := 23, k := 22 }]] }

set_option maxRecDepth 400000 in
def rec5_4 : FaceRec :=
  { s := 529,
    a := [false, true, false, true, false, true, true, true, false, false, true, true, false, true, true, true, false, true, false, true, true, true, true],
    f := [[{ f := { a := 3, cp := 23, j := 0, c := 23, twoK := 4 }, P := 23, k := 0 }], [], [{ f := { a := 23, cp := 3, j := 0, c := 3, twoK := 4 }, P := 23, k := 2 }], [], [{ f := { a := 23, cp := 3, j := 1, c := 6, twoK := 8 }, P := 23, k := 4 }], [], [], [], [{ f := { a := 23, cp := 3, j := 2, c := 12, twoK := 8 }, P := 23, k := 8 }], [{ f := { a := 23, cp := 1, j := 1, c := 2, twoK := 8 }, P := 23, k := 9 }], [], [], [{ f := { a := 3, cp := 23, j := 0, c := 23, twoK := 4 }, P := 23, k := 12 }], [], [], [], [{ f := { a := 23, cp := 1, j := 0, c := 1, twoK := 4 }, P := 23, k := 16 }], [], [{ f := { a := 23, cp := 1, j := 2, c := 4, twoK := 8 }, P := 23, k := 18 }], [], [], [], []] }

set_option maxRecDepth 400000 in
def rec5_5 : FaceRec :=
  { s := 841,
    a := [true, false, true, true, true, true, false, true, false, true, false, true, true, true, false, false, true, true, false, false, true, true, false],
    f := [[], [{ f := { a := 23, cp := 1, j := 2, c := 4, twoK := 8 }, P := 23, k := 1 }], [], [], [], [], [{ f := { a := 3, cp := 23, j := 0, c := 23, twoK := 4 }, P := 23, k := 6 }], [], [{ f := { a := 23, cp := 3, j := 0, c := 3, twoK := 4 }, P := 23, k := 8 }], [], [{ f := { a := 23, cp := 3, j := 1, c := 6, twoK := 8 }, P := 23, k := 10 }], [], [], [], [{ f := { a := 23, cp := 3, j := 2, c := 12, twoK := 8 }, P := 23, k := 14 }], [{ f := { a := 23, cp := 1, j := 1, c := 2, twoK := 8 }, P := 23, k := 15 }], [], [], [{ f := { a := 3, cp := 23, j := 0, c := 23, twoK := 4 }, P := 23, k := 18 }], [{ f := { a := 55, cp := 161, j := 0, c := 161, twoK := 4 }, P := 23, k := 19 }], [], [], [{ f := { a := 23, cp := 1, j := 0, c := 1, twoK := 4 }, P := 23, k := 22 }]] }

set_option maxRecDepth 400000 in
def rec5_6 : FaceRec :=
  { s := 961,
    a := [true, true, true, false, true, false, true, false, true, true, true, false, false, true, true, false, true, true, true, false, true, false, true],
    f := [[], [], [], [{ f := { a := 3, cp := 23, j := 0, c := 23, twoK := 4 }, P := 23, k := 3 }], [], [{ f := { a := 23, cp := 3, j := 0, c := 3, twoK := 4 }, P := 23, k := 5 }], [], [{ f := { a := 23, cp := 3, j := 1, c := 6, twoK := 8 }, P := 23, k := 7 }], [], [], [], [{ f := { a := 23, cp := 3, j := 2, c := 12, twoK := 8 }, P := 23, k := 11 }], [{ f := { a := 23, cp := 1, j := 1, c := 2, twoK := 8 }, P := 23, k := 12 }], [], [], [{ f := { a := 3, cp := 23, j := 0, c := 23, twoK := 4 }, P := 23, k := 15 }], [], [], [], [{ f := { a := 23, cp := 1, j := 0, c := 1, twoK := 4 }, P := 23, k := 19 }], [], [{ f := { a := 23, cp := 1, j := 2, c := 4, twoK := 8 }, P := 23, k := 21 }], []] }

set_option maxRecDepth 400000 in
def rec5_7 : FaceRec :=
  { s := 1201,
    a := [true, false, true, true, true, false, false, true, false, false, true, true, true, false, true, false, true, true, true, true, false, true, false],
    f := [[], [{ f := { a := 23, cp := 3, j := 1, c := 6, twoK := 8 }, P := 23, k := 1 }], [], [], [], [{ f := { a := 23, cp := 3, j := 2, c := 12, twoK := 8 }, P := 23, k := 5 }], [{ f := { a := 23, cp := 1, j := 1, c := 2, twoK := 8 }, P := 23, k := 6 }], [], [{ f := { a := 759, cp := 5, j := 0, c := 5, twoK := 4 }, P := 23, k := 8 }], [{ f := { a := 3, cp := 23, j := 0, c := 23, twoK := 4 }, P := 23, k := 9 }], [], [], [], [{ f := { a := 23, cp := 1, j := 0, c := 1, twoK := 4 }, P := 23, k := 13 }], [], [{ f := { a := 23, cp := 1, j := 2, c := 4, twoK := 8 }, P := 23, k := 15 }], [], [], [], [], [{ f := { a := 3, cp := 23, j := 0, c := 23, twoK := 4 }, P := 23, k := 20 }], [], [{ f := { a := 23, cp := 3, j := 0, c := 3, twoK := 4 }, P := 23, k := 22 }]] }

set_option maxRecDepth 400000 in
def rec5_8 : FaceRec :=
  { s := 1369,
    a := [true, true, false, true, false, true, false, true, true, true, false, false, true, true, false, true, true, true, false, true, false, true, true],
    f := [[], [], [{ f := { a := 3, cp := 23, j := 0, c := 23, twoK := 4 }, P := 23, k := 2 }], [], [{ f := { a := 23, cp := 3, j := 0, c := 3, twoK := 4 }, P := 23, k := 4 }], [], [{ f := { a := 23, cp := 3, j := 1, c := 6, twoK := 8 }, P := 23, k := 6 }], [], [], [], [{ f := { a := 23, cp := 3, j := 2, c := 12, twoK := 8 }, P := 23, k := 10 }], [{ f := { a := 23, cp := 1, j := 1, c := 2, twoK := 8 }, P := 23, k := 11 }], [], [], [{ f := { a := 3, cp := 23, j := 0, c := 23, twoK := 4 }, P := 23, k := 14 }], [], [], [], [{ f := { a := 23, cp := 1, j := 0, c := 1, twoK := 4 }, P := 23, k := 18 }], [], [{ f := { a := 23, cp := 1, j := 2, c := 4, twoK := 8 }, P := 23, k := 20 }], [], []] }

set_option maxRecDepth 400000 in
def rec5_9 : FaceRec :=
  { s := 1681,
    a := [true, false, true, false, true, true, true, true, false, true, false, true, false, true, true, true, false, false, true, true, false, true, true],
    f := [[], [{ f := { a := 23, cp := 1, j := 0, c := 1, twoK := 4 }, P := 23, k := 1 }], [], [{ f := { a := 23, cp := 1, j := 2, c := 4, twoK := 8 }, P := 23, k := 3 }], [], [], [], [], [{ f := { a := 3, cp := 23, j := 0, c := 23, twoK := 4 }, P := 23, k := 8 }], [], [{ f := { a := 23, cp := 3, j := 0, c := 3, twoK := 4 }, P := 23, k := 10 }], [], [{ f := { a := 23, cp := 3, j := 1, c := 6, twoK := 8 }, P := 23, k := 12 }], [], [], [], [{ f := { a := 23, cp := 3, j := 2, c := 12, twoK := 8 }, P := 23, k := 16 }], [{ f := { a := 23, cp := 1, j := 1, c := 2, twoK := 8 }, P := 23, k := 17 }], [], [], [{ f := { a := 3, cp := 23, j := 0, c := 23, twoK := 4 }, P := 23, k := 20 }], [], []] }

set_option maxRecDepth 400000 in
def rec5_10 : FaceRec :=
  { s := 1849,
    a := [true, true, false, true, true, true, false, true, false, true, true, true, true, false, true, false, true, false, true, true, true, false, false],
    f := [[], [], [{ f := { a := 3, cp := 23, j := 0, c := 23, twoK := 4 }, P := 23, k := 2 }], [], [], [], [{ f := { a := 23, cp := 1, j := 0, c := 1, twoK := 4 }, P := 23, k := 6 }], [], [{ f := { a := 23, cp := 1, j := 2, c := 4, twoK := 8 }, P := 23, k := 8 }], [], [], [], [], [{ f := { a := 3, cp := 23, j := 0, c := 23, twoK := 4 }, P := 23, k := 13 }], [], [{ f := { a := 23, cp := 3, j := 0, c := 3, twoK := 4 }, P := 23, k := 15 }], [], [{ f := { a := 23, cp := 3, j := 1, c := 6, twoK := 8 }, P := 23, k := 17 }], [], [], [], [{ f := { a := 23, cp := 3, j := 2, c := 12, twoK := 8 }, P := 23, k := 21 }], [{ f := { a := 23, cp := 1, j := 1, c := 2, twoK := 8 }, P := 23, k := 22 }]] }

set_option maxRecDepth 400000 in
def rec5_11 : FaceRec :=
  { s := 2041,
    a := [true, false, true, false, true, true, true, false, false, true, true, false, true, true, false, false, true, false, true, true, true, true, false],
    f := [[], [{ f := { a := 23, cp := 3, j := 0, c := 3, twoK := 4 }, P := 23, k := 1 }], [], [{ f := { a := 23, cp := 3, j := 1, c := 6, twoK := 8 }, P := 23, k := 3 }], [], [], [], [{ f := { a := 23, cp := 3, j := 2, c := 12, twoK := 8 }, P := 23, k := 7 }], [{ f := { a := 23, cp := 1, j := 1, c := 2, twoK := 8 }, P := 23, k := 8 }], [], [], [{ f := { a := 3, cp := 23, j := 0, c := 23, twoK := 4 }, P := 23, k := 11 }], [], [], [{ f := { a := 115, cp := 11, j := 0, c := 11, twoK := 4 }, P := 23, k := 14 }], [{ f := { a := 23, cp := 1, j := 0, c := 1, twoK := 4 }, P := 23, k := 15 }], [], [{ f := { a := 23, cp := 1, j := 2, c := 4, twoK := 8 }, P := 23, k := 17 }], [], [], [], [], [{ f := { a := 3, cp := 23, j := 0, c := 23, twoK := 4 }, P := 23, k := 22 }]] }

set_option maxRecDepth 400000 in
def rec5_12 : FaceRec :=
  { s := 2209,
    a := [true, true, true, true, false, true, false, true, false, true, true, true, false, false, true, true, false, true, true, true, false, true, false],
    f := [[], [], [], [], [{ f := { a := 3, cp := 23, j := 0, c := 23, twoK := 4 }, P := 23, k := 4 }], [], [{ f := { a := 23, cp := 3, j := 0, c := 3, twoK := 4 }, P := 23, k := 6 }], [], [{ f := { a := 23, cp := 3, j := 1, c := 6, twoK := 8 }, P := 23, k := 8 }], [], [], [], [{ f := { a := 23, cp := 3, j := 2, c := 12, twoK := 8 }, P := 23, k := 12 }], [{ f := { a := 23, cp := 1, j := 1, c := 2, twoK := 8 }, P := 23, k := 13 }], [], [], [{ f := { a := 3, cp := 23, j := 0, c := 23, twoK := 4 }, P := 23, k := 16 }], [], [], [], [{ f := { a := 23, cp := 1, j := 0, c := 1, twoK := 4 }, P := 23, k := 20 }], [], [{ f := { a := 23, cp := 1, j := 2, c := 4, twoK := 8 }, P := 23, k := 22 }]] }

set_option maxRecDepth 400000 in
def rec5_13 : FaceRec :=
  { s := 2521,
    a := [true, true, true, false, true, false, true, true, true, true, false, true, false, true, false, true, true, true, false, false, true, false, false],
    f := [[], [], [], [{ f := { a := 23, cp := 1, j := 0, c := 1, twoK := 4 }, P := 23, k := 3 }], [], [{ f := { a := 23, cp := 1, j := 2, c := 4, twoK := 8 }, P := 23, k := 5 }], [], [], [], [], [{ f := { a := 3, cp := 23, j := 0, c := 23, twoK := 4 }, P := 23, k := 10 }], [], [{ f := { a := 23, cp := 3, j := 0, c := 3, twoK := 4 }, P := 23, k := 12 }], [], [{ f := { a := 23, cp := 3, j := 1, c := 6, twoK := 8 }, P := 23, k := 14 }], [], [], [], [{ f := { a := 23, cp := 3, j := 2, c := 12, twoK := 8 }, P := 23, k := 18 }], [{ f := { a := 23, cp := 1, j := 1, c := 2, twoK := 8 }, P := 23, k := 19 }], [], [{ f := { a := 759, cp := 5, j := 0, c := 5, twoK := 4 }, P := 23, k := 21 }], [{ f := { a := 3, cp := 23, j := 0, c := 23, twoK := 4 }, P := 23, k := 22 }]] }

set_option maxRecDepth 400000 in
def rec5_14 : FaceRec :=
  { s := 2641,
    a := [false, true, false, true, true, true, true, false, true, false, true, false, true, true, true, false, false, true, true, false, true, true, true],
    f := [[{ f := { a := 23, cp := 1, j := 0, c := 1, twoK := 4 }, P := 23, k := 0 }], [], [{ f := { a := 23, cp := 1, j := 2, c := 4, twoK := 8 }, P := 23, k := 2 }], [], [], [], [], [{ f := { a := 3, cp := 23, j := 0, c := 23, twoK := 4 }, P := 23, k := 7 }], [], [{ f := { a := 23, cp := 3, j := 0, c := 3, twoK := 4 }, P := 23, k := 9 }], [], [{ f := { a := 23, cp := 3, j := 1, c := 6, twoK := 8 }, P := 23, k := 11 }], [], [], [], [{ f := { a := 23, cp := 3, j := 2, c := 12, twoK := 8 }, P := 23, k := 15 }], [{ f := { a := 23, cp := 1, j := 1, c := 2, twoK := 8 }, P := 23, k := 16 }], [], [], [{ f := { a := 3, cp := 23, j := 0, c := 23, twoK := 4 }, P := 23, k := 19 }], [], [], []] }

set_option maxRecDepth 400000 in
def rec5_15 : FaceRec :=
  { s := 2689,
    a := [false, false, true, true, false, true, true, true, false, true, false, true, true, true, true, false, true, false, true, false, true, true, true],
    f := [[{ f := { a := 23, cp := 3, j := 2, c := 12, twoK := 8 }, P := 23, k := 0 }], [{ f := { a := 23, cp := 1, j := 1, c := 2, twoK := 8 }, P := 23, k := 1 }], [], [], [{ f := { a := 3, cp := 23, j := 0, c := 23, twoK := 4 }, P := 23, k := 4 }], [], [], [], [{ f := { a := 23, cp := 1, j := 0, c := 1, twoK := 4 }, P := 23, k := 8 }], [], [{ f := { a := 23, cp := 1, j := 2, c := 4, twoK := 8 }, P := 23, k := 10 }], [], [], [], [], [{ f := { a := 3, cp := 23, j := 0, c := 23, twoK := 4 }, P := 23, k := 15 }], [], [{ f := { a := 23, cp := 3, j := 0, c := 3, twoK := 4 }, P := 23, k := 17 }], [], [{ f := { a := 23, cp := 3, j := 1, c := 6, twoK := 8 }, P := 23, k := 19 }], [], [], []] }

set_option maxRecDepth 400000 in
def rec5_16 : FaceRec :=
  { s := 2809,
    a := [true, false, true, true, true, false, true, false, true, true, true, true, false, true, false, true, false, true, true, true, false, false, true],
    f := [[], [{ f := { a := 3, cp := 23, j := 0, c := 23, twoK := 4 }, P := 23, k := 1 }], [], [], [], [{ f := { a := 23, cp := 1, j := 0, c := 1, twoK := 4 }, P := 23, k := 5 }], [], [{ f := { a := 23, cp := 1, j := 2, c := 4, twoK := 8 }, P := 23, k := 7 }], [], [], [], [], [{ f := { a := 3, cp := 23, j := 0, c := 23, twoK := 4 }, P := 23, k := 12 }], [], [{ f := { a := 23, cp := 3, j := 0, c := 3, twoK := 4 }, P := 23, k := 14 }], [], [{ f := { a := 23, cp := 3, j := 1, c := 6, twoK := 8 }, P := 23, k := 16 }], [], [], [], [{ f := { a := 23, cp := 3, j := 2, c := 12, twoK := 8 }, P := 23, k := 20 }], [{ f := { a := 23, cp := 1, j := 1, c := 2, twoK := 8 }, P := 23, k := 21 }], []] }

set_option maxRecDepth 400000 in
def rec5_17 : FaceRec :=
  { s := 3361,
    a := [true, false, true, true, false, false, true, false, true, true, true, true, false, true, false, true, false, true, true, true, false, false, true],
    f := [[], [{ f := { a := 3, cp := 23, j := 0, c := 23, twoK := 4 }, P := 23, k := 1 }], [], [], [{ f := { a := 115, cp := 11, j := 0, c := 11, twoK := 4 }, P := 23, k := 4 }], [{ f := { a := 23, cp := 1, j := 0, c := 1, twoK := 4 }, P := 23, k := 5 }], [], [{ f := { a := 23, cp := 1, j := 2, c := 4, twoK := 8 }, P := 23, k := 7 }], [], [], [], [], [{ f := { a := 3, cp := 23, j := 0, c := 23, twoK := 4 }, P := 23, k := 12 }], [], [{ f := { a := 23, cp := 3, j := 0, c := 3, twoK := 4 }, P := 23, k := 14 }], [], [{ f := { a := 23, cp := 3, j := 1, c := 6, twoK := 8 }, P := 23, k := 16 }], [], [], [], [{ f := { a := 23, cp := 3, j := 2, c := 12, twoK := 8 }, P := 23, k := 20 }], [{ f := { a := 23, cp := 1, j := 1, c := 2, twoK := 8 }, P := 23, k := 21 }], []] }

set_option maxRecDepth 400000 in
def rec5_18 : FaceRec :=
  { s := 3481,
    a := [true, true, false, true, false, true, true, true, true, false, true, false, true, false, true, true, true, false, false, true, true, false, true],
    f := [[], [], [{ f := { a := 23, cp := 1, j := 0, c := 1, twoK := 4 }, P := 23, k := 2 }], [], [{ f := { a := 23, cp := 1, j := 2, c := 4, twoK := 8 }, P := 23, k := 4 }], [], [], [], [], [{ f := { a := 3, cp := 23, j := 0, c := 23, twoK := 4 }, P := 23, k := 9 }], [], [{ f := { a := 23, cp := 3, j := 0, c := 3, twoK := 4 }, P := 23, k := 11 }], [], [{ f := { a := 23, cp := 3, j := 1, c := 6, twoK := 8 }, P := 23, k := 13 }], [], [], [], [{ f := { a := 23, cp := 3, j := 2, c := 12, twoK := 8 }, P := 23, k := 17 }], [{ f := { a := 23, cp := 1, j := 1, c := 2, twoK := 8 }, P := 23, k := 18 }], [], [], [{ f := { a := 3, cp := 23, j := 0, c := 23, twoK := 4 }, P := 23, k := 21 }], []] }

set_option maxRecDepth 400000 in
def rec5_19 : FaceRec :=
  { s := 3529,
    a := [true, true, false, false, true, true, false, false, true, true, false, true, false, true, true, true, true, false, true, false, true, false, true],
    f := [[], [], [{ f := { a := 23, cp := 3, j := 2, c := 12, twoK := 8 }, P := 23, k := 2 }], [{ f := { a := 23, cp := 1, j := 1, c := 2, twoK := 8 }, P := 23, k := 3 }], [], [], [{ f := { a := 3, cp := 23, j := 0, c := 23, twoK := 4 }, P := 23, k := 6 }], [{ f := { a := 55, cp := 161, j := 2, c := 644, twoK := 8 }, P := 23, k := 7 }], [], [], [{ f := { a := 23, cp := 1, j := 0, c := 1, twoK := 4 }, P := 23, k := 10 }], [], [{ f := { a := 23, cp := 1, j := 2, c := 4, twoK := 8 }, P := 23, k := 12 }], [], [], [], [], [{ f := { a := 3, cp := 23, j := 0, c := 23, twoK := 4 }, P := 23, k := 17 }], [], [{ f := { a := 23, cp := 3, j := 0, c := 3, twoK := 4 }, P := 23, k := 19 }], [], [{ f := { a := 23, cp := 3, j := 1, c := 6, twoK := 8 }, P := 23, k := 21 }], []] }

set_option maxRecDepth 400000 in
def rec5_20 : FaceRec :=
  { s := 3721,
    a := [true, true, true, false, true, false, true, false, true, true, true, false, false, true, true, false, false, true, true, false, true, false, true],
    f := [[], [], [], [{ f := { a := 3, cp := 23, j := 0, c := 23, twoK := 4 }, P := 23, k := 3 }], [], [{ f := { a := 23, cp := 3, j := 0, c := 3, twoK := 4 }, P := 23, k := 5 }], [], [{ f := { a := 23, cp := 3, j := 1, c := 6, twoK := 8 }, P := 23, k := 7 }], [], [], [], [{ f := { a := 23, cp := 3, j := 2, c := 12, twoK := 8 }, P := 23, k := 11 }], [{ f := { a := 23, cp := 1, j := 1, c := 2, twoK := 8 }, P := 23, k := 12 }], [], [], [{ f := { a := 3, cp := 23, j := 0, c := 23, twoK := 4 }, P := 23, k := 15 }], [{ f := { a := 55, cp := 23, j := 1, c := 46, twoK := 8 }, P := 23, k := 16 }], [], [], [{ f := { a := 23, cp := 1, j := 0, c := 1, twoK := 4 }, P := 23, k := 19 }], [], [{ f := { a := 23, cp := 1, j := 2, c := 4, twoK := 8 }, P := 23, k := 21 }], []] }

set_option maxRecDepth 400000 in
def rec5_21 : FaceRec :=
  { s := 4321,
    a := [false, true, true, true, false, true, false, true, true, true, true, false, true, false, true, false, true, true, true, false, false, true, true],
    f := [[{ f := { a := 3, cp := 23, j := 0, c := 23, twoK := 4 }, P := 23, k := 0 }], [], [], [], [{ f := { a := 23, cp := 1, j := 0, c := 1, twoK := 4 }, P := 23, k := 4 }], [], [{ f := { a := 23, cp := 1, j := 2, c := 4, twoK := 8 }, P := 23, k := 6 }], [], [], [], [], [{ f := { a := 3, cp := 23, j := 0, c := 23, twoK := 4 }, P := 23, k := 11 }], [], [{ f := { a := 23, cp := 3, j := 0, c := 3, twoK := 4 }, P := 23, k := 13 }], [], [{ f := { a := 23, cp := 3, j := 1, c := 6, twoK := 8 }, P := 23, k := 15 }], [], [], [], [{ f := { a := 23, cp := 3, j := 2, c := 12, twoK := 8 }, P := 23, k := 19 }], [{ f := { a := 23, cp := 1, j := 1, c := 2, twoK := 8 }, P := 23, k := 20 }], [], []] }

set_option maxRecDepth 400000 in
def rec5_22 : FaceRec :=
  { s := 4489,
    a := [true, false, false, true, true, false, true, true, true, false, true, false, true, true, true, true, false, true, false, true, false, true, true],
    f := [[], [{ f := { a := 23, cp := 3, j := 2, c := 12, twoK := 8 }, P := 23, k := 1 }], [{ f := { a := 23, cp := 1, j := 1, c := 2, twoK := 8 }, P := 23, k := 2 }], [], [], [{ f := { a := 3, cp := 23, j := 0, c := 23, twoK := 4 }, P := 23, k := 5 }], [], [], [], [{ f := { a := 23, cp := 1, j := 0, c := 1, twoK := 4 }, P := 23, k := 9 }], [], [{ f := { a := 23, cp := 1, j := 2, c := 4, twoK := 8 }, P := 23, k := 11 }], [], [], [], [], [{ f := { a := 3, cp := 23, j := 0, c := 23, twoK := 4 }, P := 23, k := 16 }], [], [{ f := { a := 23, cp := 3, j := 0, c := 3, twoK := 4 }, P := 23, k := 18 }], [], [{ f := { a := 23, cp := 3, j := 1, c := 6, twoK := 8 }, P := 23, k := 20 }], [], []] }

set_option maxRecDepth 400000 in
def rec5_23 : FaceRec :=
  { s := 5041,
    a := [true, false, false, true, true, false, false, true, true, false, true, false, true, true, true, true, false, true, false, true, false, true, true],
    f := [[], [{ f := { a := 23, cp := 3, j := 2, c := 12, twoK := 8 }, P := 23, k := 1 }], [{ f := { a := 23, cp := 1, j := 1, c := 2, twoK := 8 }, P := 23, k := 2 }], [], [], [{ f := { a := 3, cp := 23, j := 0, c := 23, twoK := 4 }, P := 23, k := 5 }], [{ f := { a := 55, cp := 23, j := 1, c := 46, twoK := 8 }, P := 23, k := 6 }], [], [], [{ f := { a := 23, cp := 1, j := 0, c := 1, twoK := 4 }, P := 23, k := 9 }], [], [{ f := { a := 23, cp := 1, j := 2, c := 4, twoK := 8 }, P := 23, k := 11 }], [], [], [], [], [{ f := { a := 3, cp := 23, j := 0, c := 23, twoK := 4 }, P := 23, k := 16 }], [], [{ f := { a := 23, cp := 3, j := 0, c := 3, twoK := 4 }, P := 23, k := 18 }], [], [{ f := { a := 23, cp := 3, j := 1, c := 6, twoK := 8 }, P := 23, k := 20 }], [], []] }

set_option maxRecDepth 400000 in
def rec5_24 : FaceRec :=
  { s := 5161,
    a := [true, false, false, true, true, true, false, true, false, true, true, true, true, false, true, false, true, false, true, true, true, false, false],
    f := [[], [{ f := { a := 759, cp := 5, j := 0, c := 5, twoK := 4 }, P := 23, k := 1 }], [{ f := { a := 3, cp := 23, j := 0, c := 23, twoK := 4 }, P := 23, k := 2 }], [], [], [], [{ f := { a := 23, cp := 1, j := 0, c := 1, twoK := 4 }, P := 23, k := 6 }], [], [{ f := { a := 23, cp := 1, j := 2, c := 4, twoK := 8 }, P := 23, k := 8 }], [], [], [], [], [{ f := { a := 3, cp := 23, j := 0, c := 23, twoK := 4 }, P := 23, k := 13 }], [], [{ f := { a := 23, cp := 3, j := 0, c := 3, twoK := 4 }, P := 23, k := 15 }], [], [{ f := { a := 23, cp := 3, j := 1, c := 6, twoK := 8 }, P := 23, k := 17 }], [], [], [], [{ f := { a := 23, cp := 3, j := 2, c := 12, twoK := 8 }, P := 23, k := 21 }], [{ f := { a := 23, cp := 1, j := 1, c := 2, twoK := 8 }, P := 23, k := 22 }]] }

set_option maxRecDepth 400000 in
def rec5_25 : FaceRec :=
  { s := 5329,
    a := [true, true, true, false, false, true, true, false, true, true, true, false, true, false, true, true, true, true, false, true, false, true, false],
    f := [[], [], [], [{ f := { a := 23, cp := 3, j := 2, c := 12, twoK := 8 }, P := 23, k := 3 }], [{ f := { a := 23, cp := 1, j := 1, c := 2, twoK := 8 }, P := 23, k := 4 }], [], [], [{ f := { a := 3, cp := 23, j := 0, c := 23, twoK := 4 }, P := 23, k := 7 }], [], [], [], [{ f := { a := 23, cp := 1, j := 0, c := 1, twoK := 4 }, P := 23, k := 11 }], [], [{ f := { a := 23, cp := 1, j := 2, c := 4, twoK := 8 }, P := 23, k := 13 }], [], [], [], [], [{ f := { a := 3, cp := 23, j := 0, c := 23, twoK := 4 }, P := 23, k := 18 }], [], [{ f := { a := 23, cp := 3, j := 0, c := 3, twoK := 4 }, P := 23, k := 20 }], [], [{ f := { a := 23, cp := 3, j := 1, c := 6, twoK := 8 }, P := 23, k := 22 }]] }

set_option maxRecDepth 400000 in
def rec5_26 : FaceRec :=
  { s := 5569,
    a := [true, false, true, true, true, false, true, false, true, true, true, true, false, true, false, true, false, true, true, true, false, false, true],
    f := [[], [{ f := { a := 3, cp := 23, j := 0, c := 23, twoK := 4 }, P := 23, k := 1 }], [], [], [], [{ f := { a := 23, cp := 1, j := 0, c := 1, twoK := 4 }, P := 23, k := 5 }], [], [{ f := { a := 23, cp := 1, j := 2, c := 4, twoK := 8 }, P := 23, k := 7 }], [], [], [], [], [{ f := { a := 3, cp := 23, j := 0, c := 23, twoK := 4 }, P := 23, k := 12 }], [], [{ f := { a := 23, cp := 3, j := 0, c := 3, twoK := 4 }, P := 23, k := 14 }], [], [{ f := { a := 23, cp := 3, j := 1, c := 6, twoK := 8 }, P := 23, k := 16 }], [], [], [], [{ f := { a := 23, cp := 3, j := 2, c := 12, twoK := 8 }, P := 23, k := 20 }], [{ f := { a := 23, cp := 1, j := 1, c := 2, twoK := 8 }, P := 23, k := 21 }], []] }

set_option maxRecDepth 400000 in
def rec5_27 : FaceRec :=
  { s := 6001,
    a := [false, false, true, true, false, true, true, false, false, true, false, true, true, true, true, false, true, false, true, false, true, true, true],
    f := [[{ f := { a := 23, cp := 3, j := 2, c := 12, twoK := 8 }, P := 23, k := 0 }], [{ f := { a := 23, cp := 1, j := 1, c := 2, twoK := 8 }, P := 23, k := 1 }], [], [], [{ f := { a := 3, cp := 23, j := 0, c := 23, twoK := 4 }, P := 23, k := 4 }], [], [], [{ f := { a := 115, cp := 11, j := 0, c := 11, twoK := 4 }, P := 23, k := 7 }], [{ f := { a := 23, cp := 1, j := 0, c := 1, twoK := 4 }, P := 23, k := 8 }], [], [{ f := { a := 23, cp := 1, j := 2, c := 4, twoK := 8 }, P := 23, k := 10 }], [], [], [], [], [{ f := { a := 3, cp := 23, j := 0, c := 23, twoK := 4 }, P := 23, k := 15 }], [], [{ f := { a := 23, cp := 3, j := 0, c := 3, twoK := 4 }, P := 23, k := 17 }], [], [{ f := { a := 23, cp := 3, j := 1, c := 6, twoK := 8 }, P := 23, k := 19 }], [], [], []] }

set_option maxRecDepth 400000 in
def rec5_28 : FaceRec :=
  { s := 6169,
    a := [true, false, true, true, true, false, false, true, true, false, true, true, true, false, true, false, true, true, true, true, false, true, false],
    f := [[], [{ f := { a := 23, cp := 3, j := 1, c := 6, twoK := 8 }, P := 23, k := 1 }], [], [], [], [{ f := { a := 23, cp := 3, j := 2, c := 12, twoK := 8 }, P := 23, k := 5 }], [{ f := { a := 23, cp := 1, j := 1, c := 2, twoK := 8 }, P := 23, k := 6 }], [], [], [{ f := { a := 3, cp := 23, j := 0, c := 23, twoK := 4 }, P := 23, k := 9 }], [], [], [], [{ f := { a := 23, cp := 1, j := 0, c := 1, twoK := 4 }, P := 23, k := 13 }], [], [{ f := { a := 23, cp := 1, j := 2, c := 4, twoK := 8 }, P := 23, k := 15 }], [], [], [], [], [{ f := { a := 3, cp := 23, j := 0, c := 23, twoK := 4 }, P := 23, k := 20 }], [], [{ f := { a := 23, cp := 3, j := 0, c := 3, twoK := 4 }, P := 23, k := 22 }]] }

set_option maxRecDepth 400000 in
def rec5_29 : FaceRec :=
  { s := 6241,
    a := [true, true, false, true, false, true, true, true, true, false, true, false, true, false, true, true, true, false, false, true, true, false, true],
    f := [[], [], [{ f := { a := 23, cp := 1, j := 0, c := 1, twoK := 4 }, P := 23, k := 2 }], [], [{ f := { a := 23, cp := 1, j := 2, c := 4, twoK := 8 }, P := 23, k := 4 }], [], [], [], [], [{ f := { a := 3, cp := 23, j := 0, c := 23, twoK := 4 }, P := 23, k := 9 }], [], [{ f := { a := 23, cp := 3, j := 0, c := 3, twoK := 4 }, P := 23, k := 11 }], [], [{ f := { a := 23, cp := 3, j := 1, c := 6, twoK := 8 }, P := 23, k := 13 }], [], [], [], [{ f := { a := 23, cp := 3, j := 2, c := 12, twoK := 8 }, P := 23, k := 17 }], [{ f := { a := 23, cp := 1, j := 1, c := 2, twoK := 8 }, P := 23, k := 18 }], [], [], [{ f := { a := 3, cp := 23, j := 0, c := 23, twoK := 4 }, P := 23, k := 21 }], []] }

set_option maxRecDepth 400000 in
def rec5_30 : FaceRec :=
  { s := 6889,
    a := [true, true, false, true, false, true, false, true, true, true, false, false, true, true, false, true, true, true, false, true, false, true, true],
    f := [[], [], [{ f := { a := 3, cp := 23, j := 0, c := 23, twoK := 4 }, P := 23, k := 2 }], [], [{ f := { a := 23, cp := 3, j := 0, c := 3, twoK := 4 }, P := 23, k := 4 }], [], [{ f := { a := 23, cp := 3, j := 1, c := 6, twoK := 8 }, P := 23, k := 6 }], [], [], [], [{ f := { a := 23, cp := 3, j := 2, c := 12, twoK := 8 }, P := 23, k := 10 }], [{ f := { a := 23, cp := 1, j := 1, c := 2, twoK := 8 }, P := 23, k := 11 }], [], [], [{ f := { a := 3, cp := 23, j := 0, c := 23, twoK := 4 }, P := 23, k := 14 }], [], [], [], [{ f := { a := 23, cp := 1, j := 0, c := 1, twoK := 4 }, P := 23, k := 18 }], [], [{ f := { a := 23, cp := 1, j := 2, c := 4, twoK := 8 }, P := 23, k := 20 }], [], []] }

set_option maxRecDepth 400000 in
def rec5_31 : FaceRec :=
  { s := 7561,
    a := [true, false, true, false, true, true, true, false, false, true, true, false, true, true, true, false, true, false, true, true, true, true, false],
    f := [[], [{ f := { a := 23, cp := 3, j := 0, c := 3, twoK := 4 }, P := 23, k := 1 }], [], [{ f := { a := 23, cp := 3, j := 1, c := 6, twoK := 8 }, P := 23, k := 3 }], [], [], [], [{ f := { a := 23, cp := 3, j := 2, c := 12, twoK := 8 }, P := 23, k := 7 }], [{ f := { a := 23, cp := 1, j := 1, c := 2, twoK := 8 }, P := 23, k := 8 }], [], [], [{ f := { a := 3, cp := 23, j := 0, c := 23, twoK := 4 }, P := 23, k := 11 }], [], [], [], [{ f := { a := 23, cp := 1, j := 0, c := 1, twoK := 4 }, P := 23, k := 15 }], [], [{ f := { a := 23, cp := 1, j := 2, c := 4, twoK := 8 }, P := 23, k := 17 }], [], [], [], [], [{ f := { a := 3, cp := 23, j := 0, c := 23, twoK := 4 }, P := 23, k := 22 }]] }

set_option maxRecDepth 400000 in
def rec5_32 : FaceRec :=
  { s := 7681,
    a := [false, true, true, true, false, false, true, true, false, false, true, true, false, true, false, true, true, true, true, false, true, false, true],
    f := [[{ f := { a := 23, cp := 3, j := 1, c := 6, twoK := 8 }, P := 23, k := 0 }], [], [], [], [{ f := { a := 23, cp := 3, j := 2, c := 12, twoK := 8 }, P := 23, k := 4 }], [{ f := { a := 23, cp := 1, j := 1, c := 2, twoK := 8 }, P := 23, k := 5 }], [], [], [{ f := { a := 3, cp := 23, j := 0, c := 23, twoK := 4 }, P := 23, k := 8 }], [{ f := { a := 55, cp := 23, j := 1, c := 46, twoK := 8 }, P := 23, k := 9 }], [], [], [{ f := { a := 23, cp := 1, j := 0, c := 1, twoK := 4 }, P := 23, k := 12 }], [], [{ f := { a := 23, cp := 1, j := 2, c := 4, twoK := 8 }, P := 23, k := 14 }], [], [], [], [], [{ f := { a := 3, cp := 23, j := 0, c := 23, twoK := 4 }, P := 23, k := 19 }], [], [{ f := { a := 23, cp := 3, j := 0, c := 3, twoK := 4 }, P := 23, k := 21 }], []] }

set_option maxRecDepth 400000 in
def rec5_33 : FaceRec :=
  { s := 7921,
    a := [true, true, false, true, true, true, false, true, false, true, true, true, true, false, true, false, true, false, true, true, true, false, false],
    f := [[], [], [{ f := { a := 3, cp := 23, j := 0, c := 23, twoK := 4 }, P := 23, k := 2 }], [], [], [], [{ f := { a := 23, cp := 1, j := 0, c := 1, twoK := 4 }, P := 23, k := 6 }], [], [{ f := { a := 23, cp := 1, j := 2, c := 4, twoK := 8 }, P := 23, k := 8 }], [], [], [], [], [{ f := { a := 3, cp := 23, j := 0, c := 23, twoK := 4 }, P := 23, k := 13 }], [], [{ f := { a := 23, cp := 3, j := 0, c := 3, twoK := 4 }, P := 23, k := 15 }], [], [{ f := { a := 23, cp := 3, j := 1, c := 6, twoK := 8 }, P := 23, k := 17 }], [], [], [], [{ f := { a := 23, cp := 3, j := 2, c := 12, twoK := 8 }, P := 23, k := 21 }], [{ f := { a := 23, cp := 1, j := 1, c := 2, twoK := 8 }, P := 23, k := 22 }]] }

set_option maxRecDepth 400000 in
def rec5_34 : FaceRec :=
  { s := 8089,
    a := [true, true, true, false, false, true, true, false, true, true, true, false, true, false, true, true, true, true, false, true, false, true, false],
    f := [[], [], [], [{ f := { a := 23, cp := 3, j := 2, c := 12, twoK := 8 }, P := 23, k := 3 }], [{ f := { a := 23, cp := 1, j := 1, c := 2, twoK := 8 }, P := 23, k := 4 }], [], [], [{ f := { a := 3, cp := 23, j := 0, c := 23, twoK := 4 }, P := 23, k := 7 }], [], [], [], [{ f := { a := 23, cp := 1, j := 0, c := 1, twoK := 4 }, P := 23, k := 11 }], [], [{ f := { a := 23, cp := 1, j := 2, c := 4, twoK := 8 }, P := 23, k := 13 }], [], [], [], [], [{ f := { a := 3, cp := 23, j := 0, c := 23, twoK := 4 }, P := 23, k := 18 }], [], [{ f := { a := 23, cp := 3, j := 0, c := 3, twoK := 4 }, P := 23, k := 20 }], [], [{ f := { a := 23, cp := 3, j := 1, c := 6, twoK := 8 }, P := 23, k := 22 }]] }

set_option maxRecDepth 400000 in
def rec5_35 : FaceRec :=
  { s := 8761,
    a := [false, false, true, true, false, true, true, true, false, true, false, true, true, true, true, false, true, false, true, false, true, true, true],
    f := [[{ f := { a := 23, cp := 3, j := 2, c := 12, twoK := 8 }, P := 23, k := 0 }], [{ f := { a := 23, cp := 1, j := 1, c := 2, twoK := 8 }, P := 23, k := 1 }], [], [], [{ f := { a := 3, cp := 23, j := 0, c := 23, twoK := 4 }, P := 23, k := 4 }], [], [], [], [{ f := { a := 23, cp := 1, j := 0, c := 1, twoK := 4 }, P := 23, k := 8 }], [], [{ f := { a := 23, cp := 1, j := 2, c := 4, twoK := 8 }, P := 23, k := 10 }], [], [], [], [], [{ f := { a := 3, cp := 23, j := 0, c := 23, twoK := 4 }, P := 23, k := 15 }], [], [{ f := { a := 23, cp := 3, j := 0, c := 3, twoK := 4 }, P := 23, k := 17 }], [], [{ f := { a := 23, cp := 3, j := 1, c := 6, twoK := 8 }, P := 23, k := 19 }], [], [], []] }


/-- The thirty six records of the prime twenty three. -/
def data5 : List FaceRec :=
  [rec5_0, rec5_1, rec5_2, rec5_3, rec5_4, rec5_5, rec5_6, rec5_7, rec5_8, rec5_9, rec5_10, rec5_11, rec5_12, rec5_13, rec5_14, rec5_15, rec5_16, rec5_17, rec5_18, rec5_19, rec5_20, rec5_21, rec5_22, rec5_23, rec5_24, rec5_25, rec5_26, rec5_27, rec5_28, rec5_29, rec5_30, rec5_31, rec5_32, rec5_33, rec5_34, rec5_35]

-- Every base class has a record.
set_option maxRecDepth 400000 in
theorem data5_classes : ∀ s ∈ residualClasses, ∃ e ∈ data5, e.s = s := by
  decide

-- Every residue that is not allowed stores a progression with period 23 and
-- offset the residue.
set_option maxRecDepth 400000 in
theorem data5_cells : ∀ e ∈ data5, ∀ t < 23, e.a.getD t false = false →
    ∃ g, g ∈ e.f.getD t ([] : List Nine.Stage4Data.Prog4) ∧ g.P = 23 ∧ g.k = t := by
  decide

-- The facts of every stored face progression.
set_option maxRecDepth 400000 in
theorem data5_facts : ∀ e ∈ data5, ∀ c ∈ e.f, ∀ g ∈ c, FaceFacts 23 e.s g := by
  decide

-- Every table has twenty three entries.
set_option maxRecDepth 400000 in
theorem data5_shapes : ∀ e ∈ data5, e.a.length = 23 ∧ e.f.length = 23 := by
  decide

-- The tables hold 529 allowed residues in total.
set_option maxRecDepth 400000 in
theorem table_count5 : (data5.flatMap (fun e => e.a)).count true = 529 := by
  decide

-- The records store 299 face progressions in total.
set_option maxRecDepth 400000 in
theorem face_count5 : (data5.flatMap (fun e => e.f.flatMap id)).length = 299 := by
  decide

#print axioms data5_classes
#print axioms data5_cells
#print axioms data5_facts
#print axioms data5_shapes
#print axioms table_count5
#print axioms face_count5

end Nine.Stage5Data
