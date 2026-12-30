import Proofs.Stage5Data

/- Fifth stage: the prime 23.

   The fourth stage leaves undecided the integers whose index has all three
   residues allowed modulo 13, 17 and 19 (Proofs/Stage4.lean). This module adds
   the prime 23 by the face cover of Proofs/Faces.lean: for every base class,
   the residue of the index modulo 23 either is allowed (299 residues are not:
   they have a face progression) or lies in a face progression, a family whose
   moduli divide 9240 * 23 and whose certificate holds along the whole face.
   The result:

   - every n at least two that the fourth stage decides is solvable, and so is
     every n at least two whose index has a residue modulo 23 that is not
     allowed for its base class (Residual5 below);

   - a least counterexample is undecided after the fifth stage.

   Every statement is unconditional. Lean core only, in the style of
   Proofs/Stage4.lean. Existence for every n at least two is not claimed. -/
namespace Nine.Stage5
open Nine.Fractions Nine.Straus Nine.Cover Nine.Laws Nine.Stage4Data Nine.Stage4 Nine.Faces Nine.Stage5Data

/-- The modulus of the fifth stage: 9240 * 4199 * 23. -/
def M5 : Nat := 892371480

/-- An integer is undecided after the fifth stage when the fourth stage leaves
    it undecided and the residue of its index modulo 23 is allowed for its
    base class. -/
def Residual5 (n : Nat) : Prop :=
  Residual4 (n % 38798760) = true ∧ InFaceTables data5 23 M5 n = true

/-- The fifth-stage cover: every integer at least two that is not undecided
    after the fifth stage is solvable. -/
theorem reduce5 (n : Nat) (hn : 2 ≤ n) (h : ¬ Residual5 n) : Solvable n := by
  by_cases h9 : n % 9240 ∈ residualClasses
  · exact face_cover (fun m => Residual4 (m % 38798760) = true)
      (fun m hm hm5 => reduce_mod38798760 m hm (by
        cases hx : Residual4 (m % 38798760) with
        | true => exact absurd hx hm5
        | false => rfl)) 23 96577 M5 (by decide) (by decide) (by decide) (by decide)
      data5 data5_classes data5_cells data5_facts n hn h9 h
  · exact reduce_mod9240 n hn h9

/-- A least counterexample is undecided after the fifth stage: a prime one mod
    twenty four whose index has all three residues allowed modulo 13, 17 and
    19 and an allowed residue modulo 23. -/
theorem least5 (n : Nat) (hn : 2 ≤ n) (h : ¬ Solvable n) (_hmin : ∀ m, 2 ≤ m → m < n → Solvable m) :
    Residual5 n :=
  Classical.byContradiction (fun hc => h (reduce5 n hn hc))

#print axioms reduce5
#print axioms least5

end Nine.Stage5
