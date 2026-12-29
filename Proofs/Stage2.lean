import Proofs.Laws

/- Second stage: the residual classes modulo 120120.

   The uniform cover leaves thirty six classes modulo 9240. This module
   refines them by the prime thirteen. For an odd layer c and a three mod
   four, the third master condition 16ac | n(n+a)(n+a+4c) follows from
   ac | n(n+a)(n+a+4c) once 4 | n + a, because (n+a)(n+a+4c) is then a
   multiple of sixteen. The conditions are therefore periodic with a period
   dividing 120120 = 9240 * 13 for the twelve families kept here, each with
   4a and ac dividing 120120. A kernel enumeration over the thirteen lifts of
   the thirty six classes shows that every lift either carries a certificate
   for one of the twelve families or is one of 369 classes modulo 120120.
   The result:

   - every n at least two whose residue modulo 120120 avoids the 369 classes
     is solvable;

   - a least counterexample is a prime p one mod twenty four whose residue
     modulo 120120 lies in the 369 classes.

   Every statement is unconditional. Lean core only, in the style of
   Proofs/Cover.lean. Existence for every n at least two is not claimed. -/
namespace Nine.Stage2
open Nine.Fractions Nine.Straus Nine.Cover Nine.Laws

set_option maxHeartbeats 1600000

/-! ## The odd-layer form of the master family -/

/-- For an odd layer c and a three mod four, the third master condition may
    be checked modulo a*c alone once 4 | n + a. -/
theorem family_odd (n a c : Nat) (hn : 2 ≤ n) (ha4 : a % 4 = 3) (hc2 : c % 2 = 1)
    (d1 : 4 ∣ n + a) (d2 : 4*a ∣ n*(n + a + 4*c))
    (d3 : a*c ∣ n*(n + a)*(n + a + 4*c)) : Solvable n := by
  have ha : 0 < a := by omega
  have hc : 0 < c := by omega
  have hodd : (a * c) % 2 = 1 := by
    obtain ⟨a₁, ha'⟩ : ∃ a₁, a = 2 * a₁ + 1 := ⟨a / 2, by omega⟩
    have e : a * c = 2 * (a₁ * c) + c := by rw [ha', Nat.add_mul, Nat.one_mul] <;> nr
    omega
  obtain ⟨x, hx⟩ := d1
  have e3 : n * (n + a) * (n + a + 4 * c) = 16 * (n * x * (x + c)) := by
    rw [hx] <;> nr
  obtain ⟨t, ht⟩ := d3
  have hdiv : (2 : Nat) ^ 4 ∣ a * c * t := by
    rw [show (2 : Nat) ^ 4 = 16 from rfl]
    exact ⟨n * x * (x + c), by rw [← ht, e3]⟩
  obtain ⟨t₁, ht₁⟩ := odd_dvd_pow_two_mul (d := a * c) hodd 4 t hdiv
  have d3' : 16 * a * c ∣ n * (n + a) * (n + a + 4 * c) := by
    refine ⟨t₁, ?_⟩
    rw [ht, ht₁, show (2 : Nat) ^ 4 = 16 from rfl] <;> nr
  exact general_family n a c hn ha hc ⟨x, hx⟩ d2 d3'

/-! ## Residue certificates of the second stage -/

/-- The twelve second-stage families (a, c), all with c odd and a three mod
    four, and with 4a and ac dividing 120120. -/
def fams2 : List (Nat × Nat) :=
  [(39, 5), (7, 13), (91, 5), (11, 13), (11, 39), (39, 11),
   (11, 65), (11, 195), (195, 11), (143, 7), (143, 21), (7, 143)]

/-- The residual classes modulo 120120: the lifts of the thirty six classes
    that none of the twelve families covers. -/
def residualClasses2 : List Nat :=
  [1, 289, 361, 529, 841, 961, 1201, 1369, 1681, 1849, 2209, 2521, 2641, 2689, 2809, 3361,
   3481, 3721, 4321, 4489, 5041, 5329, 5569, 6001, 6169, 6241, 6889, 7561, 7681, 7921, 8089,
   8761, 9241, 9409, 9601, 10201, 10441, 10609, 10921, 11281, 11449, 11761, 11881, 12049,
   12601, 12721, 12769, 13729, 14281, 14401, 14569, 15241, 15409, 15481, 16129, 16801, 17161,
   18001, 18481, 18649, 18769, 18841, 19009, 19321, 19681, 20161, 20329, 20521, 21121, 21169,
   21289, 21841, 21961, 22201, 22801, 22969, 23521, 23641, 23809, 24049, 24481, 24649, 24721,
   26041, 26161, 26401, 26569, 27721, 27889, 28009, 28081, 28681, 28921, 29401, 29569, 29761,
   29929, 30241, 30409, 30529, 31081, 31201, 31249, 31441, 32041, 32209, 32761, 32881, 33049,
   33289, 33721, 33889, 33961, 34609, 35281, 35641, 36481, 36961, 37129, 37249, 37321, 37489,
   37801, 38329, 38641, 38809, 39001, 39601, 39649, 40321, 40441, 40489, 40681, 41449, 42001,
   42121, 42961, 43129, 43201, 44521, 44641, 44881, 45049, 46201, 46369, 46489, 46561, 46729,
   47041, 47161, 47401, 47569, 48049, 48241, 48409, 48721, 48889, 49009, 49561, 49729, 49921,
   50521, 51361, 51529, 51769, 52369, 52441, 53089, 53881, 54121, 54289, 54961, 55441, 55609,
   55729, 55801, 55969, 56281, 56401, 56809, 57121, 57289, 57481, 57649, 57961, 58081, 58249,
   58801, 58921, 58969, 59161, 59929, 60481, 60601, 60769, 61441, 61681, 62329, 63001, 63361,
   63529, 64201, 64849, 64969, 65209, 65521, 65641, 65881, 66049, 66361, 66529, 66721, 66889,
   67201, 67321, 67369, 68041, 68161, 68209, 69001, 69169, 69841, 70009, 70249, 70849, 71569,
   72361, 72601, 72769, 73441, 73921, 74209, 74281, 74449, 74761, 74881, 75121, 75769, 75961,
   76129, 76441, 76561, 76729, 77281, 77401, 77449, 77641, 78241, 78409, 78961, 79081, 79249,
   79489, 79921, 80089, 80161, 80809, 81481, 82009, 82681, 83329, 83521, 83689, 84121, 84361,
   84529, 84841, 85201, 85369, 85681, 85801, 85849, 86641, 86689, 87481, 87649, 88201, 88321,
   88489, 88729, 89161, 89329, 90049, 90721, 90841, 91081, 92401, 92569, 92689, 92929, 93241,
   93361, 93601, 94249, 94441, 94609, 94921, 95041, 95089, 95209, 95761, 96121, 96721, 97561,
   97969, 98401, 98569, 98641, 99289, 99961, 100081, 100489, 101641, 101929, 102001, 102481,
   102601, 102841, 103009, 103321, 103489, 103849, 104161, 104281, 104329, 104449, 105121,
   105169, 105361, 105961, 106129, 106681, 106969, 107209, 107641, 108529, 109201, 109321,
   109561, 109729, 110401, 110881, 111049, 111169, 111409, 111721, 111841, 112081, 112249,
   112561, 112921, 113401, 113521, 113569, 113689, 114241, 114409, 115201, 115369, 116041,
   116209, 116449, 116881, 117049, 117121, 118441, 118561, 118801, 119641]

/-- The certificate of the pair (a, c) at the residue r of the period 120120:
    the pair is admissible, its period divides 120120, and the master
    conditions in their odd-layer form hold at r. -/
abbrev Valid2 (a c r : Nat) : Prop :=
  0 < a ∧ 0 < c ∧ a % 4 = 3 ∧ c % 2 = 1 ∧ 4 * a ∣ 120120 ∧ a * c ∣ 120120 ∧
  (r + a) % 4 = 0 ∧ (r * (r + a + 4 * c)) % (4 * a) = 0 ∧
  (r * (r + a) * (r + a + 4 * c)) % (a * c) = 0

/-- A residue is covered when one of the twelve families carries a
    certificate. -/
def Covers2 (r : Nat) : Bool := fams2.any (fun p => decide (Valid2 p.1 p.2 r))

/-- Residues agree with their representatives modulo every divisor of the
    period. -/
theorem mod_residue2 (n r D : Nat) (hD : D ∣ 120120) (h : n % 120120 = r) :
    n % D = r % D := by
  have e := Nat.mod_mod_of_dvd (c := D) (b := 120120) n hD
  rw [h] at e
  exact e.symm

/-- From a certificate at the residue r the master conditions hold for every
    n with residue r modulo the period. -/
theorem bridge2 (n r a c : Nat) (hn : 2 ≤ n) (hr : n % 120120 = r)
    (hv : Valid2 a c r) : Solvable n := by
  obtain ⟨ha, hc, ha4, hc2, hD2, hD3, h1, h2, h3⟩ := hv
  have m0 : n % 4 = r % 4 := mod_residue2 n r 4 (by decide) hr
  have m1 : n % (4 * a) = r % (4 * a) := mod_residue2 n r (4 * a) hD2 hr
  have m2 : n % (a * c) = r % (a * c) := mod_residue2 n r (a * c) hD3 hr
  have d1 : 4 ∣ n + a := by
    apply Nat.dvd_of_mod_eq_zero
    rw [residue_add n r a 4 m0]
    exact h1
  have d2 : 4 * a ∣ n * (n + a + 4 * c) := by
    apply Nat.dvd_of_mod_eq_zero
    have e2 : (n + a + 4 * c) % (4 * a) = (r + a + 4 * c) % (4 * a) :=
      residue_add (n + a) (r + a) (4 * c) (4 * a) (residue_add n r a (4 * a) m1)
    have e3 : n * (n + a + 4 * c) % (4 * a) = r * (r + a + 4 * c) % (4 * a) :=
      residue_mul n r (n + a + 4 * c) (r + a + 4 * c) (4 * a) m1 e2
    rw [e3]
    exact h2
  have d3 : a * c ∣ n * (n + a) * (n + a + 4 * c) := by
    apply Nat.dvd_of_mod_eq_zero
    have f1 : (n + a) % (a * c) = (r + a) % (a * c) := residue_add n r a (a * c) m2
    have f2 : (n + a + 4 * c) % (a * c) = (r + a + 4 * c) % (a * c) :=
      residue_add (n + a) (r + a) (4 * c) (a * c) f1
    have f3 : (n * (n + a)) % (a * c) = (r * (r + a)) % (a * c) :=
      residue_mul n r (n + a) (r + a) (a * c) m2 f1
    have f4 : n * (n + a) * (n + a + 4 * c) % (a * c)
        = r * (r + a) * (r + a + 4 * c) % (a * c) :=
      residue_mul (n * (n + a)) (r * (r + a)) (n + a + 4 * c) (r + a + 4 * c)
        (a * c) f3 f2
    rw [f4]
    exact h3
  exact family_odd n a c hn ha4 hc2 d1 d2 d3

/-! ## The enumeration of the thirteen lifts -/

-- Every lift s + 9240 * i (i < 13) of a residual class s modulo 9240 is
-- covered by one of the twelve families or is one of the 369 classes.
set_option maxRecDepth 40000 in
theorem enum2 : ∀ i < 13, ∀ s ∈ residualClasses,
    Covers2 (s + 9240 * i) = true ∨ s + 9240 * i ∈ residualClasses2 := by
  decide

/-! ## The reduction -/

/-- The second-stage cover. Every n at least two whose residue modulo 120120
    is not one of the 369 residual classes is solvable. -/
theorem reduce_mod120120 (n : Nat) (hn : 2 ≤ n)
    (h : n % 120120 ∉ residualClasses2) : Solvable n := by
  by_cases h9 : n % 9240 ∈ residualClasses
  · obtain ⟨r, hr⟩ : ∃ r, n % 120120 = r := ⟨n % 120120, rfl⟩
    have h9240 : 9240 ∣ 120120 := by decide
    have m0 := Nat.mod_mod_of_dvd (c := 9240) (b := 120120) n h9240
    rw [hr] at m0
    have hs : r % 9240 ∈ residualClasses := by rw [m0]; exact h9
    have hi : r / 9240 < 13 := by omega
    have key := enum2 (r / 9240) hi (r % 9240) hs
    have heq : r % 9240 + 9240 * (r / 9240) = r := by omega
    rw [heq] at key
    rcases key with hcov | hres
    · unfold Covers2 at hcov
      obtain ⟨p, _, hd⟩ := List.any_eq_true.mp hcov
      have hv : Valid2 p.1 p.2 r := of_decide_eq_true hd
      exact bridge2 n r p.1 p.2 hn hr hv
    · exfalso
      apply h
      rw [hr]
      exact hres
  · exact reduce_mod9240 n hn h9

/-- The list has 369 distinct classes, all reducing to one of the thirty six
    classes modulo 9240. -/
set_option maxRecDepth 40000 in
theorem residualClasses2_length : residualClasses2.length = 369 := rfl

set_option maxRecDepth 40000 in
theorem residualClasses2_mod9240 : ∀ s ∈ residualClasses2, s % 9240 ∈ residualClasses := by
  decide

set_option maxRecDepth 40000 in
theorem residualClasses2_nodup : residualClasses2.Nodup := by decide

/-- A least counterexample is a prime p one mod twenty four whose residue
    modulo 120120 is one of the 369 residual classes. -/
theorem least_reduce_mod120120 (n : Nat) (hn : 2 ≤ n) (h : ¬ Solvable n)
    (hmin : ∀ m, 2 ≤ m → m < n → Solvable m) :
    n % 24 = 1 ∧ n % 120120 ∈ residualClasses2 ∧
      ∀ a b, 2 ≤ a → 2 ≤ b → a * b ≠ n :=
  ⟨(least_reduce n hn h hmin).1,
    Classical.byContradiction (fun hc => h (reduce_mod120120 n hn hc)),
    (least_reduce n hn h hmin).2⟩

#print axioms family_odd
#print axioms mod_residue2
#print axioms bridge2
#print axioms enum2
#print axioms reduce_mod120120
#print axioms residualClasses2_length
#print axioms residualClasses2_mod9240
#print axioms residualClasses2_nodup
#print axioms least_reduce_mod120120

end Nine.Stage2
