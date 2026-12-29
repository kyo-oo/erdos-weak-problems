import Proofs.Laws

/- Second stage: the residual classes modulo 120120.

   The uniform cover leaves thirty six classes modulo 9240. This module
   refines them by the prime thirteen through the unified layer law. A
   family is a triple (a, c', j): the layer is c = 2^j * c' with c' odd, and
   the certificate of the triple at a residue r of the period reads

     4a | 120120,  c' | 120120,  2^K | 120120 with K = (j + 5) / 2,
     r + a = 0 (mod 2^K),  r + 4c = 0 (mod a),  r (r + a) = 0 (mod c').

   These are the hypotheses of the unified layer law in valuation form at
   n = r, and each is periodic with a period dividing 120120 = 9240 * 13.
   A kernel enumeration over the thirteen lifts of each of the thirty six
   classes shows that 171 of the 468 lifts carry a certificate for one of
   twenty families and that the other 297 lifts are exactly the classes
   listed below. The result:

   - every n at least two whose residue modulo 120120 avoids the 297
     classes is solvable;

   - a least counterexample is a prime p one mod twenty four whose residue
     modulo 120120 lies in the 297 classes.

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

/-- The twenty second-stage families (a, c', j): the layer is c = 2^j * c'
    with c' odd, and 4a, c' and the power 2^((j+5)/2) divide 120120. -/
def fams2 : List (Nat × Nat × Nat) :=
  [(15, 13, 1), (39, 1, 1), (39, 5, 0), (39, 13, 1), (455, 3, 1), (39, 11, 0), (7, 13, 0),
   (7, 13, 1), (7, 13, 2), (11, 13, 0), (11, 39, 0), (11, 65, 0), (11, 195, 0), (55, 13, 1),
   (195, 11, 0), (39, 55, 1), (143, 21, 0), (143, 7, 0), (143, 21, 2), (231, 13, 1)]

/-- The residual classes modulo 120120: the lifts of the thirty six classes
    that none of the twenty families covers. -/
def residualClasses2 : List Nat :=
  [1, 289, 361, 529, 841, 961, 1369, 1681, 1849, 2209, 2521, 2641, 2689, 2809, 3361, 3481,
   3721, 4489, 5041, 5329, 6001, 6169, 6241, 6889, 7561, 7921, 8089, 8761, 9409, 9601, 10201,
   10609, 10921, 11449, 11761, 11881, 12049, 12601, 12721, 12769, 13729, 14281, 14401, 14569,
   15409, 16129, 17161, 18001, 18481, 18649, 18769, 18841, 19009, 19321, 19681, 20329, 20521,
   21121, 21289, 21841, 21961, 22201, 22801, 22969, 23521, 23641, 24049, 24481, 24649, 24721,
   26041, 26569, 27889, 28009, 28081, 28681, 28921, 29401, 29569, 29761, 29929, 30241, 30409,
   31201, 31249, 31441, 32041, 32209, 32761, 32881, 33049, 33289, 33721, 33889, 34609, 35281,
   35641, 36481, 36961, 37129, 37249, 37489, 37801, 38809, 39001, 39601, 39649, 40321, 40489,
   40681, 42121, 42961, 43129, 44521, 44641, 45049, 46201, 46369, 46489, 46561, 46729, 47041,
   47161, 47401, 48049, 48409, 48721, 48889, 49009, 49729, 49921, 50521, 51529, 51769, 52441,
   53089, 53881, 54289, 54961, 55441, 55609, 55729, 55969, 56281, 56401, 56809, 57121, 57289,
   57481, 57649, 57961, 58081, 58249, 58801, 58969, 59929, 60601, 60769, 61441, 61681, 62329,
   63001, 63361, 63529, 64201, 64969, 65209, 65521, 65641, 65881, 66049, 66361, 66529, 66889,
   67201, 67321, 67369, 68041, 68209, 69001, 69169, 70009, 70249, 70849, 71569, 72361, 72601,
   72769, 73441, 73921, 74281, 74449, 74881, 75121, 76129, 76441, 76561, 76729, 77281, 77401,
   77449, 78241, 78961, 79081, 79249, 79489, 80089, 80161, 80809, 81481, 82681, 83329, 83521,
   83689, 84361, 84529, 84841, 85201, 85369, 85801, 85849, 86641, 87481, 87649, 88201, 88321,
   88489, 88729, 89161, 90049, 90721, 90841, 91081, 92401, 92569, 92689, 93361, 93601, 94249,
   94441, 94609, 94921, 95089, 95209, 96121, 96721, 97561, 97969, 98401, 98569, 98641, 99289,
   99961, 100081, 100489, 101641, 101929, 102001, 103009, 103321, 103489, 104281, 104329,
   104449, 105121, 105169, 105361, 106129, 106681, 107209, 107641, 109201, 109321, 109561,
   109729, 110881, 111049, 111409, 111721, 111841, 112081, 112249, 112561, 112921, 113401,
   113569, 113689, 114409, 115201, 115369, 116041, 116209, 116449, 117049, 117121, 118561,
   118801]

/-- The certificate of the family (a, c', j) at the residue r of the period
    120120: the family is admissible, its period divides 120120, and the
    hypotheses of the unified layer law hold at r. -/
abbrev Valid2 (a cp j r : Nat) : Prop :=
  0 < a ∧ 0 < cp ∧ cp % 2 = 1 ∧ 4 * a ∣ 120120 ∧ cp ∣ 120120 ∧
  2 ^ ((j + 5) / 2) ∣ 120120 ∧
  (r + a) % 2 ^ ((j + 5) / 2) = 0 ∧ (r + 4 * (2 ^ j * cp)) % a = 0 ∧
  (r * (r + a)) % cp = 0

/-- A residue is covered when one of the twenty families carries a
    certificate. -/
def Covers2 (r : Nat) : Bool := fams2.any (fun p => decide (Valid2 p.1 p.2.1 p.2.2 r))

/-- Residues agree with their representatives modulo every divisor of the
    period. -/
theorem mod_residue2 (n r D : Nat) (hD : D ∣ 120120) (h : n % 120120 = r) :
    n % D = r % D := by
  have e := Nat.mod_mod_of_dvd (c := D) (b := 120120) n hD
  rw [h] at e
  exact e.symm

/-- From a certificate at the residue r the hypotheses of the unified layer
    law hold for every odd n with residue r modulo the period. -/
theorem bridge2 (n r a cp j : Nat) (hn : 2 ≤ n) (hn2 : n % 2 = 1)
    (hr : n % 120120 = r) (hv : Valid2 a cp j r) : Solvable n := by
  obtain ⟨ha, hcp, hcp2, hD4, hDcp, hDK, h1, h2, h3⟩ := hv
  have hDa : a ∣ 120120 := Nat.dvd_trans (Nat.dvd_mul_left a 4) hD4
  have mK : n % 2 ^ ((j + 5) / 2) = r % 2 ^ ((j + 5) / 2) :=
    mod_residue2 n r (2 ^ ((j + 5) / 2)) hDK hr
  have mA : n % a = r % a := mod_residue2 n r a hDa hr
  have mcp : n % cp = r % cp := mod_residue2 n r cp hDcp hr
  have hv' : 2 ^ ((j + 5) / 2) ∣ n + a := by
    apply Nat.dvd_of_mod_eq_zero
    rw [residue_add n r a (2 ^ ((j + 5) / 2)) mK]
    exact h1
  have hd : a ∣ n + 4 * (2 ^ j * cp) := by
    apply Nat.dvd_of_mod_eq_zero
    rw [residue_add n r (4 * (2 ^ j * cp)) a mA]
    exact h2
  have hca : cp ∣ n * (n + a) := by
    apply Nat.dvd_of_mod_eq_zero
    rw [residue_mul n r (n + a) (r + a) cp mcp (residue_add n r a cp mcp)]
    exact h3
  exact layer_val n a (2 ^ j * cp) j cp ((j + 5) / 2) hn hn2 hcp2 rfl hca hd hv' (by omega)

/-! ## The enumeration of the thirteen lifts -/

/-- Every residual class modulo 9240 is one mod twenty four. -/
theorem residual_classes_mod24 : ∀ s ∈ residualClasses, s % 24 = 1 := by decide

-- Every lift s + 9240 * i (i < 13) of a residual class s modulo 9240 is
-- covered by one of the twenty families or is one of the 297 classes.
set_option maxRecDepth 40000 in
theorem enum2 : ∀ i < 13, ∀ s ∈ residualClasses,
    Covers2 (s + 9240 * i) = true ∨ s + 9240 * i ∈ residualClasses2 := by
  decide

/-! ## The reduction -/

/-- The second-stage cover. Every n at least two whose residue modulo 120120
    is not one of the 297 residual classes is solvable. -/
theorem reduce_mod120120 (n : Nat) (hn : 2 ≤ n)
    (h : n % 120120 ∉ residualClasses2) : Solvable n := by
  by_cases h9 : n % 9240 ∈ residualClasses
  · obtain ⟨r, hr⟩ : ∃ r, n % 120120 = r := ⟨n % 120120, rfl⟩
    have h9240 : 9240 ∣ 120120 := by decide
    have m0 := Nat.mod_mod_of_dvd (c := 9240) (b := 120120) n h9240
    rw [hr] at m0
    have hs : r % 9240 ∈ residualClasses := by rw [m0]; exact h9
    have e24 := Nat.mod_mod_of_dvd (c := 24) (b := 9240) n (by decide)
    have h24 : n % 24 = 1 := by rw [← e24]; exact residual_classes_mod24 _ h9
    have hn2 : n % 2 = 1 := by omega
    have hi : r / 9240 < 13 := by omega
    have key := enum2 (r / 9240) hi (r % 9240) hs
    have heq : r % 9240 + 9240 * (r / 9240) = r := by omega
    rw [heq] at key
    rcases key with hcov | hres
    · unfold Covers2 at hcov
      obtain ⟨p, _, hd⟩ := List.any_eq_true.mp hcov
      have hv : Valid2 p.1 p.2.1 p.2.2 r := of_decide_eq_true hd
      exact bridge2 n r p.1 p.2.1 p.2.2 hn hn2 hr hv
    · exfalso
      apply h
      rw [hr]
      exact hres
  · exact reduce_mod9240 n hn h9

-- The list has 297 distinct classes, all reducing to one of the thirty six
-- classes modulo 9240.
set_option maxRecDepth 40000 in
theorem residualClasses2_length : residualClasses2.length = 297 := rfl

set_option maxRecDepth 40000 in
theorem residualClasses2_mod9240 : ∀ s ∈ residualClasses2, s % 9240 ∈ residualClasses := by
  decide

set_option maxRecDepth 40000 in
theorem residualClasses2_nodup : residualClasses2.Nodup := by decide

/-- A least counterexample is a prime p one mod twenty four whose residue
    modulo 120120 is one of the 297 residual classes. -/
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
#print axioms residual_classes_mod24
#print axioms enum2
#print axioms reduce_mod120120
#print axioms residualClasses2_length
#print axioms residualClasses2_mod9240
#print axioms residualClasses2_nodup
#print axioms least_reduce_mod120120

end Nine.Stage2
