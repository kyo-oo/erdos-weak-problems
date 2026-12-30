import Proofs.Stage4

/- Face stages: adding a prime to the cover without any enumeration.

   The fourth stage (Proofs/Stage4.lean) covers the indices of a base class
   by faces of period 13, 17 and 19 and by the tables of the allowed residues.
   A further prime p is added in the same way. A family whose moduli divide
   9240 * p certifies, for a base class s, every index i with i = k (mod p)
   as soon as it certifies the index k (prog_transfer of the fourth stage):
   such a progression is a face in the direction of p, and whether a residue
   rho modulo p has a face depends on the class s and the prime p alone.

   A record of a prime holds, for one base class, the Boolean table of the
   allowed residues modulo p and the face progression of every residue that
   is not allowed. The face cover below combines such records with any
   earlier cover: an integer is solvable unless the earlier cover leaves it
   undecided and the residue of its index modulo p is allowed. No enumeration
   of indices is needed: the kernel only checks the facts of the stored face
   progressions and that every residue without a face is allowed.

   Every statement is unconditional. Lean core only, in the style of
   Proofs/Stage4.lean. -/
namespace Nine.Faces
open Nine.Fractions Nine.Straus Nine.Cover Nine.Laws Nine.Stage4Data Nine.Stage4

/-- The record of one base class for one prime. -/
structure FaceRec where
  s : Nat
  a : List Bool
  f : List (List Prog4)
  deriving DecidableEq

/-- The facts of a face progression g of period p for the base class s: the
    family is admissible, the period is p, every modulus of the certificate
    divides the step 9240 * p between two indices of the face, the certificate
    holds at the start of the face, and the layer and the power are
    consistent. -/
abbrev FaceFacts (p : Nat) (s : Nat) (g : Prog4) : Prop :=
  0 < g.f.a ∧ 0 < g.f.cp ∧ g.f.cp % 2 = 1 ∧ g.k < g.P ∧ g.P = p ∧
  (9240 * p) % g.f.twoK = 0 ∧ (9240 * p) % g.f.a = 0 ∧ (9240 * p) % g.f.cp = 0 ∧
  Cond4 g.f (s + 9240 * g.k) ∧ g.f.c = 2 ^ g.f.j * g.f.cp ∧ g.f.twoK = 2 ^ ((g.f.j + 5) / 2)

/-- The index of n at the modulus M = 9240 * Q is in the tables of its base
    class when its residue modulo p is allowed there. -/
def InFaceTables (data : List FaceRec) (p M : Nat) (n : Nat) : Bool :=
  data.any (fun e => decide (e.s = n % 9240) && e.a.getD ((n % M / 9240) % p) false)

/-- Residues agree with their representatives modulo every divisor of the
    period. -/
theorem mod_residue (n r D M : Nat) (hD : D ∣ M) (h : n % M = r) : n % D = r % D := by
  have e := Nat.mod_mod_of_dvd (c := D) (b := M) n hD
  rw [h] at e
  exact e.symm

/-- The face cover. Let Prev describe the integers an earlier cover leaves
    undecided, so that every integer at least two without Prev is solvable.
    Let M = 9240 * Q with Q positive and divisible by p, and let the records
    of the prime p
    cover every base class, every residue without a face being allowed. Then
    every integer n at least two of a residual base class is solvable unless
    Prev holds for n and the residue of its index modulo p is allowed. -/
theorem face_cover (Prev : Nat → Prop) (hprev : ∀ m, 2 ≤ m → ¬ Prev m → Solvable m)
    (p Q M : Nat) (hM : M = 9240 * Q) (hQ : p ∣ Q) (hQ0 : 0 < Q) (hp0 : 0 < p) (data : List FaceRec)
    (hclasses : ∀ s ∈ residualClasses, ∃ e ∈ data, e.s = s)
    (hcells : ∀ e ∈ data, ∀ t < p, e.a.getD t false = false →
      ∃ g, g ∈ e.f.getD t ([] : List Prog4) ∧ g.P = p ∧ g.k = t)
    (hfacts : ∀ e ∈ data, ∀ c ∈ e.f, ∀ g ∈ c, FaceFacts p e.s g)
    (n : Nat) (hn : 2 ≤ n) (h9 : n % 9240 ∈ residualClasses)
    (h : ¬ (Prev n ∧ InFaceTables data p M n = true)) : Solvable n := by
  by_cases hp : Prev n
  · obtain ⟨e, he, hes⟩ := hclasses _ h9
    have h9240 : 9240 ∣ M := by rw [hM]; exact Nat.dvd_mul_right 9240 Q
    have hlt : n % M < M := Nat.mod_lt n (by omega)
    have hle : M ≤ 9240 * Q := by rw [hM]; exact Nat.le_refl _
    have h1 : n % M < 9240 * Q := Nat.lt_of_lt_of_le hlt hle
    have hi : n % M / 9240 < Q := by omega
    -- the residue of the index modulo p is not allowed
    have hnot : e.a.getD ((n % M / 9240) % p) false ≠ true := by
      intro ht
      have hall : InFaceTables data p M n = true :=
        List.any_eq_true.mpr ⟨e, he, by rw [decide_eq_true hes, ht]; rfl⟩
      exact h ⟨hp, hall⟩
    have hf := hcells e he ((n % M / 9240) % p) (Nat.mod_lt _ hp0) (by
      cases hb : e.a.getD ((n % M / 9240) % p) false with
      | true => exact absurd hb hnot
      | false => rfl)
    obtain ⟨g, hg, hP, hk⟩ := hf
    obtain ⟨c, hc, hgc⟩ := mem_of_getD e.f ((n % M / 9240) % p) g hg
    have hfac := hfacts e he c hc g hgc
    obtain ⟨_, _, hcp2, _, _, hDK, hDa, hDcp, hcond, hcc, htwoK⟩ := hfac
    -- the index of n and the progression
    have hDK' : g.f.twoK ∣ 9240 * p := Nat.dvd_of_mod_eq_zero hDK
    have hDa' : g.f.a ∣ 9240 * p := Nat.dvd_of_mod_eq_zero hDa
    have hDcp' : g.f.cp ∣ 9240 * p := Nat.dvd_of_mod_eq_zero hDcp
    have hdv : p * ((n % M / 9240) / p) + (n % M / 9240) % p = n % M / 9240 :=
      Nat.div_add_mod (n % M / 9240) p
    have hsplit := Nat.mod_add_div (n % M) 9240
    have hm := Nat.mod_mod_of_dvd (c := 9240) (b := M) n h9240
    have hres : n % M = n % 9240 + 9240 * (n % M / 9240) := by omega
    have hcond' : Cond4 g.f (n % 9240 + 9240 * g.k) := by rw [← hes]; exact hcond
    have hc2 : Cond4 g.f (n % M) := by
      have tr := prog_transfer (n % 9240) g.k p ((n % M / 9240) / p) g.f hDK' hDa' hDcp' hcond'
      rw [hk, Nat.add_comm ((n % M / 9240) % p) (p * ((n % M / 9240) / p)), hdv] at tr
      rw [hres]
      exact tr
    -- every modulus of the family divides the period
    have hstep : 9240 * p ∣ M := by
      obtain ⟨u, hu⟩ := hQ
      refine ⟨u, ?_⟩
      rw [hM, hu]
      nr
    have period_of (D : Nat) (hD : D ∣ 9240 * p) : D ∣ M := Nat.dvd_trans hD hstep
    have mK : n % g.f.twoK = n % M % g.f.twoK :=
      mod_residue n (n % M) g.f.twoK M (period_of _ hDK') rfl
    have mA : n % g.f.a = n % M % g.f.a := mod_residue n (n % M) g.f.a M (period_of _ hDa') rfl
    have mcp : n % g.f.cp = n % M % g.f.cp :=
      mod_residue n (n % M) g.f.cp M (period_of _ hDcp') rfl
    have e24 := Nat.mod_mod_of_dvd (c := 24) (b := 9240) n (by decide)
    have h24 : n % 24 = 1 := by rw [← e24]; exact Stage2.residual_classes_mod24 _ h9
    exact bridge4 n (n % M) g.f hn (by omega) mK mA mcp hcp2 hcc htwoK hc2
  · exact hprev n hn hp

/-- The face stage: the face cover for every integer at least two, the integers
    of the other base classes being solvable by the uniform cover. -/
theorem face_stage (Prev : Nat → Prop) (hprev : ∀ m, 2 ≤ m → ¬ Prev m → Solvable m)
    (p Q M : Nat) (hM : M = 9240 * Q) (hQ : p ∣ Q) (hQ0 : 0 < Q) (hp0 : 0 < p) (data : List FaceRec)
    (hclasses : ∀ s ∈ residualClasses, ∃ e ∈ data, e.s = s)
    (hcells : ∀ e ∈ data, ∀ t < p, e.a.getD t false = false →
      ∃ g, g ∈ e.f.getD t ([] : List Prog4) ∧ g.P = p ∧ g.k = t)
    (hfacts : ∀ e ∈ data, ∀ c ∈ e.f, ∀ g ∈ c, FaceFacts p e.s g)
    (n : Nat) (hn : 2 ≤ n) (h : ¬ (Prev n ∧ InFaceTables data p M n = true)) : Solvable n := by
  by_cases h9 : n % 9240 ∈ residualClasses
  · exact face_cover Prev hprev p Q M hM hQ hQ0 hp0 data hclasses hcells hfacts n hn h9 h
  · exact reduce_mod9240 n hn h9

end Nine.Faces

#print axioms Nine.Faces.mod_residue
#print axioms Nine.Faces.face_cover
#print axioms Nine.Faces.face_stage
