import Proofs.Stage4Data

/- Fourth stage: the residual classes modulo 38798760 = 9240 * 13 * 17 * 19.

   The third stage leaves 3324 classes modulo 2042040. This module refines
   them by the prime nineteen with the same uniform layer certificate. For a
   base class s and a family f (shift a, odd part cp of the layer c = 2^j * cp,
   power twoK = 2^((j+5)/2)), the certificate

     r + a = 0 (mod twoK),   r + 4c = 0 (mod a),   r (r + a) = 0 (mod cp)

   holds at r = s + 9240 * i along arithmetic progressions of the index i:
   with P = lcm(a / gcd(a, 9240), cp / gcd(cp, 9240)), every modulus of the
   certificate divides 9240 * P, so the certificate at s + 9240 * k implies
   it at s + 9240 * (k + P * q) for every q (prog_transfer). Each progression
   (f, P, k) is checked once by the kernel at k (Proofs/Stage4Data.lean).
   A progression of period 13, 17 or 19 is a face of the box of indices of
   its base class, and the records store every face progression in the cell
   of its residue (577 progressions). Every index i < 4199 of every base class lies in a face
   progression or has, for each of the primes 13, 17 and 19, its residue among
   the allowed residues of the base class (tables with 1187 entries). This
   needs no enumeration of indices: every residue that is not allowed has its
   own face progression (face_complete13, 17, 19), which contains every index
   of that residue. 106049 indices lie in a face and 45115 have all three
   residues allowed. (The independent certificate
   Checks/stage4_certificate.py shows that progressions of period 221, 247,
   323 and 4199 cover 6449 of the latter indices, so 38666 indices lie in no
   progression at all; the enumeration here does not need them.) The result:

   - every n at least two whose residue modulo 38798760 is not residual
     (Residual4 below: an index with all three residues allowed) is solvable;

   - a least counterexample is a prime p one mod twenty four whose residue
     modulo 38798760 is residual.

   Every statement is unconditional. Lean core only, in the style of
   Proofs/Stage3.lean. Existence for every n at least two is not claimed. -/
namespace Nine.Stage4
open Nine.Fractions Nine.Straus Nine.Cover Nine.Laws Nine.Stage4Data

set_option maxHeartbeats 32000000

/-- The faces of the record d: the index i lies in a face progression when
    the progression stored for its residue modulo 19, 17 or 13 contains it. -/
def Face4 (d : Class4) (i : Nat) : Bool :=
  ((d.f19.getD (i % 19) ([] : List Prog4)) ++ (d.f17.getD (i % 17) ([] : List Prog4)) ++
    (d.f13.getD (i % 13) ([] : List Prog4))).any (fun p => decide (i % p.P = p.k))

/-- The index i of the class record d is residual when each of its residues
    modulo 13, 17 and 19 is allowed for d. -/
def InTables4 (d : Class4) (i : Nat) : Bool :=
  d.a13.getD (i % 13) false && d.a17.getD (i % 17) false && d.a19.getD (i % 19) false

/-- A residue r below the period is residual when its index is residual for
    its base class. Only residues below the period are meant: for them the
    index is r / 9240 and the base class is r % 9240. -/
def Residual4 (r : Nat) : Bool :=
  data4.any (fun d => decide (d.s = r % 9240) && InTables4 d (r / 9240))

/-- An index in a face progression lies in a progression with all its facts. -/
theorem face_progression (d : Class4) (hd : d ∈ data4) (i : Nat) (h : Face4 d i = true) :
    ∃ p, ProgFacts d.s p ∧ i % p.P = p.k := by
  unfold Face4 at h
  obtain ⟨p, hp, hd2⟩ := List.any_eq_true.mp h
  rcases List.mem_append.mp hp with hp | hp
  · rcases List.mem_append.mp hp with hp | hp
    · obtain ⟨g, hg, hpg⟩ := mem_of_getD d.f19 (i % 19) p hp
      exact ⟨p, facts19 d hd g hg p hpg, of_decide_eq_true hd2⟩
    · obtain ⟨g, hg, hpg⟩ := mem_of_getD d.f17 (i % 17) p hp
      exact ⟨p, facts17 d hd g hg p hpg, of_decide_eq_true hd2⟩
  · obtain ⟨g, hg, hpg⟩ := mem_of_getD d.f13 (i % 13) p hp
    exact ⟨p, facts13 d hd g hg p hpg, of_decide_eq_true hd2⟩

/-! ## Periodicity and the bridge -/

/-- Residues agree with their representatives modulo every divisor of the
    period. -/
theorem mod_residue4 (n r D : Nat) (hD : D ∣ 38798760) (h : n % 38798760 = r) :
    n % D = r % D := by
  have e := Nat.mod_mod_of_dvd (c := D) (b := 38798760) n hD
  rw [h] at e
  exact e.symm

/-- A residue shifts freely by a multiple of the modulus. -/
theorem mod_shift (r W q D : Nat) (hD : D ∣ W) : (r + W * q) % D = r % D := by
  obtain ⟨m, hm⟩ := hD
  simp only [Nat.add_mod, hm, Nat.mul_assoc, Nat.mul_mod_right, Nat.add_zero, Nat.mod_mod]

/-- The periodicity of the certificate along the progressions. -/
theorem prog_transfer (s k P q : Nat) (f : Fam4)
    (hDK : f.twoK ∣ 9240 * P) (hDa : f.a ∣ 9240 * P) (hDcp : f.cp ∣ 9240 * P)
    (hc : Cond4 f (s + 9240 * k)) : Cond4 f (s + 9240 * (k + P * q)) := by
  obtain ⟨h1, h2, h3⟩ := hc
  have e : s + 9240 * (k + P * q) = (s + 9240 * k) + (9240 * P) * q := by nr
  refine ⟨?_, ?_, ?_⟩
  · rw [e, Nat.add_mod, mod_shift (s + 9240 * k) (9240 * P) q f.twoK hDK, ← Nat.add_mod]
    exact h1
  · rw [e, Nat.add_mod, mod_shift (s + 9240 * k) (9240 * P) q f.a hDa, ← Nat.add_mod]
    exact h2
  · have hA : ((s + 9240 * (k + P * q)) % f.cp) = (s + 9240 * k) % f.cp := by
      rw [e, mod_shift (s + 9240 * k) (9240 * P) q f.cp hDcp]
    have hB : ((s + 9240 * (k + P * q)) + f.a) % f.cp = (s + 9240 * k + f.a) % f.cp := by
      rw [e, Nat.add_mod, mod_shift (s + 9240 * k) (9240 * P) q f.cp hDcp, ← Nat.add_mod]
    rw [Nat.mul_mod, hA, hB, ← Nat.mul_mod]
    exact h3

/-- From the certificate at r and the agreement of n with r modulo the
    three moduli, n is solvable. -/
theorem bridge4 (n r : Nat) (f : Fam4) (hn : 2 ≤ n) (hn2 : n % 2 = 1)
    (mK : n % f.twoK = r % f.twoK) (mA : n % f.a = r % f.a) (mcp : n % f.cp = r % f.cp)
    (hcp2 : f.cp % 2 = 1) (hcc : f.c = 2 ^ f.j * f.cp) (htwoK : f.twoK = 2 ^ ((f.j + 5) / 2))
    (hc : Cond4 f r) : Solvable n := by
  obtain ⟨h1, h2, h3⟩ := hc
  have hv' : f.twoK ∣ n + f.a := by
    apply Nat.dvd_of_mod_eq_zero
    rw [residue_add n r f.a f.twoK mK]
    exact h1
  have hd : f.a ∣ n + 4 * f.c := by
    apply Nat.dvd_of_mod_eq_zero
    rw [residue_add n r (4 * f.c) f.a mA]
    exact h2
  have hca : f.cp ∣ n * (n + f.a) := by
    apply Nat.dvd_of_mod_eq_zero
    rw [residue_mul n r (n + f.a) (r + f.a) f.cp mcp (residue_add n r f.a f.cp mcp)]
    exact h3
  have hv : 2 ^ ((f.j + 5) / 2) ∣ n + f.a := by rw [← htwoK]; exact hv'
  exact layer_val n f.a f.c f.j f.cp ((f.j + 5) / 2) hn hn2 hcp2 hcc hca hd hv (by omega)

/-! ## The enumeration of the 4199 lifts -/

/-- Every index of every class record lies in a face progression or has all
    three residues allowed: a residue that is not allowed has its own face
    progression, which contains every index of that residue. -/
theorem enum4 (d : Class4) (hd : d ∈ data4) (i : Nat) : Face4 d i = true ∨ InTables4 d i = true := by
  unfold Face4 InTables4
  cases h13 : d.a13.getD (i % 13) false with
  | true =>
    cases h17 : d.a17.getD (i % 17) false with
    | true =>
      cases h19 : d.a19.getD (i % 19) false with
      | true => exact Or.inr rfl
      | false =>
        obtain ⟨p, hp, hP, hk⟩ := face_complete19 d hd (i % 19) (by omega) h19
        left
        refine List.any_eq_true.mpr ⟨p,
          List.mem_append_right ((d.f19.getD (i % 19) ([] : List Prog4)) ++ d.f17.getD (i % 17) ([] : List Prog4))
            (List.mem_append_left (d.f17.getD (i % 17) ([] : List Prog4)) hp), ?_⟩
        rw [hP, hk]
        exact decide_eq_true rfl
    | false =>
      obtain ⟨p, hp, hP, hk⟩ := face_complete17 d hd (i % 17) (by omega) h17
      left
      refine List.any_eq_true.mpr ⟨p,
        List.mem_append_right ((d.f19.getD (i % 19) ([] : List Prog4)) ++ d.f17.getD (i % 17) ([] : List Prog4))
          (List.mem_append_right (d.f19.getD (i % 19) ([] : List Prog4)) hp), ?_⟩
      rw [hP, hk]
      exact decide_eq_true rfl
  | false =>
    obtain ⟨p, hp, hP, hk⟩ := face_complete13 d hd (i % 13) (by omega) h13
    left
    refine List.any_eq_true.mpr ⟨p,
      List.mem_append_right ((d.f19.getD (i % 19) ([] : List Prog4)) ++ d.f17.getD (i % 17) ([] : List Prog4)) hp, ?_⟩
    rw [hP, hk]
    exact decide_eq_true rfl

/-! ## The reduction -/

/-- A progression covering the index of r in the record of its base class
    solves every n at least two with residue r. -/
theorem progression_solves (n r : Nat) (d : Class4) (hd : d ∈ data4) (hds : d.s = r % 9240)
    (hn : 2 ≤ n) (hr : n % 38798760 = r) (h9 : n % 9240 ∈ residualClasses)
    (hcov : ∃ p, ProgFacts d.s p ∧ r / 9240 % p.P = p.k) : Solvable n := by
  have e24 := Nat.mod_mod_of_dvd (c := 24) (b := 9240) n (by decide)
  have h24 : n % 24 = 1 := by rw [← e24]; exact Stage2.residual_classes_mod24 _ h9
  have hn2 : n % 2 = 1 := by omega
  obtain ⟨p, hfacts, himod⟩ := hcov
  obtain ⟨_, _, hcp2, hkP, hP, hDK, hDa, hDcp, hcond, hcc, htwoK⟩ := hfacts
  have hDK' : p.f.twoK ∣ 9240 * p.P := Nat.dvd_of_mod_eq_zero hDK
  have hDa' : p.f.a ∣ 9240 * p.P := Nat.dvd_of_mod_eq_zero hDa
  have hDcp' : p.f.cp ∣ 9240 * p.P := Nat.dvd_of_mod_eq_zero hDcp
  have hdv : p.P * (r / 9240 / p.P) + p.k = r / 9240 := by
    have hdm := Nat.div_add_mod (r / 9240) p.P
    rw [himod] at hdm
    exact hdm
  have h9240 : 9240 * (p.k + p.P * (r / 9240 / p.P)) = 9240 * (r / 9240) := by
    rw [Nat.add_comm p.k (p.P * (r / 9240 / p.P)),
      congrArg (fun t => 9240 * t) hdv.symm]
  have hr_eq : r % 9240 + 9240 * (p.k + p.P * (r / 9240 / p.P)) = r := by
    rw [h9240]
    omega
  have hcond' : Cond4 p.f (r % 9240 + 9240 * p.k) := by rw [← hds]; exact hcond
  have hc2 : Cond4 p.f r := by
    have := prog_transfer (r % 9240) p.k p.P (r / 9240 / p.P) p.f hDK' hDa' hDcp' hcond'
    rw [hr_eq] at this
    exact this
  -- every modulus of a family divides the period
  have hMu : 38798760 = 9240 * 4199 := by decide
  obtain ⟨u, hu⟩ := hP
  have period_of (D : Nat) (hD : D ∣ 9240 * p.P) : D ∣ 38798760 := by
    obtain ⟨w, hw⟩ := hD
    refine ⟨w * u, ?_⟩
    have e1 : 38798760 = 9240 * (p.P * u) := by rw [← hu]
    have e2 : 9240 * (p.P * u) = (9240 * p.P) * u := by nr
    rw [e1, e2, hw]
    nr
  have mK : n % p.f.twoK = r % p.f.twoK :=
    mod_residue4 n r p.f.twoK (period_of p.f.twoK hDK') hr
  have mA : n % p.f.a = r % p.f.a := mod_residue4 n r p.f.a (period_of p.f.a hDa') hr
  have mcp : n % p.f.cp = r % p.f.cp := mod_residue4 n r p.f.cp (period_of p.f.cp hDcp') hr
  exact bridge4 n r p.f hn hn2 mK mA mcp hcp2 hcc htwoK hc2

/-- The fourth-stage cover. Every n at least two whose residue modulo
    38798760 is not residual is solvable. -/
theorem reduce_mod38798760 (n : Nat) (hn : 2 ≤ n)
    (h : Residual4 (n % 38798760) = false) : Solvable n := by
  by_cases h9 : n % 9240 ∈ residualClasses
  · obtain ⟨r, hr⟩ : ∃ r, n % 38798760 = r := ⟨n % 38798760, rfl⟩
    have h9240 : 9240 ∣ 38798760 := by decide
    have m0 := Nat.mod_mod_of_dvd (c := 9240) (b := 38798760) n h9240
    rw [hr] at m0
    have hs : r % 9240 ∈ residualClasses := by rw [m0]; exact h9
    obtain ⟨d, hd, hds⟩ := data4_classes _ hs
    rcases enum4 d hd (r / 9240) with hcov | hres
    · exact progression_solves n r d hd hds hn hr h9 (face_progression d hd (r / 9240) hcov)
    · exfalso
      unfold Residual4 at h
      rw [hr] at h
      have hall : data4.any (fun e => decide (e.s = r % 9240) && InTables4 e (r / 9240)) = true :=
        List.any_eq_true.mpr ⟨d, hd, by rw [decide_eq_true hds, hres]; rfl⟩
      rw [hall] at h
      exact Bool.noConfusion h
  · exact reduce_mod9240 n hn h9

/-- A least counterexample is a prime p one mod twenty four whose residue
    modulo 38798760 is residual. -/
theorem least_reduce_mod38798760 (n : Nat) (hn : 2 ≤ n) (h : ¬ Solvable n)
    (hmin : ∀ m, 2 ≤ m → m < n → Solvable m) :
    n % 24 = 1 ∧ Residual4 (n % 38798760) = true ∧
      ∀ a b, 2 ≤ a → 2 ≤ b → a * b ≠ n :=
  ⟨(least_reduce n hn h hmin).1,
    Classical.byContradiction (fun hc => h (reduce_mod38798760 n hn (by
      cases hres : Residual4 (n % 38798760) with
      | true => exact absurd hres hc
      | false => rfl))),
    (least_reduce n hn h hmin).2⟩

#print axioms mod_residue4
#print axioms mod_shift
#print axioms prog_transfer
#print axioms bridge4
#print axioms face_progression
#print axioms progression_solves
#print axioms enum4
#print axioms reduce_mod38798760
#print axioms least_reduce_mod38798760

end Nine.Stage4
