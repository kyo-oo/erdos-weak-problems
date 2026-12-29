import Proofs.Straus

/- Four over n: the uniform cover of the hard class.

   The campaign reduction leaves the integers n one mod twenty four. This
   module covers that class by uniform master families. For a pair (a, c)
   with a three mod four, the master identity n*(x+y+c) = 4*x*y with
   c | x*y takes the shape

       x = (n + a)/4,   y = n*(x + c)/a,   z = x*y/c,

   and the three numbers are positive integers as soon as

       4 | n + a,   4*a | n*(n + a + 4*c),   16*a*c | n*(n + a)*(n + a + 4*c).

   These are congruence conditions on n. Twelve pairs (a, c) are kept. The
   internal period is 73920, the least common multiple of 9240 and of the
   twelve periods 16*a*c. A kernel enumeration checks that every integer one
   mod twenty four is either a residual integer (its residue modulo 9240 is
   one of thirty six classes) or carries a certificate for one of the twelve
   pairs. The result:

   - every n at least two whose residue modulo 9240 avoids thirty six
     explicit classes is solvable;
   - in particular every n at least two with n not congruent to
     1, 121, 169, 289, 361, 529 modulo 840 is solvable;
   - a least counterexample is a prime p one mod twenty four whose
     residue modulo 9240 lies in the thirty six classes.

   Every statement is unconditional. Lean core only, in the style of
   Proofs/Straus.lean. Existence for every n at least two is not claimed:
   the thirty six classes remain. -/
namespace Nine.Cover
open Nine.Fractions Nine.Straus

set_option maxHeartbeats 1600000

/-- Ring-normalization over Nat with core lemmas only. -/
macro "nr" : tactic =>
  `(tactic| simp [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc, Nat.mul_add,
                 Nat.add_mul, Nat.mul_one, Nat.one_mul, Nat.add_comm,
                 Nat.add_left_comm, Nat.add_assoc])

/-! ## The general master family -/

/-- The uniform master family. Under the three divisibility conditions the
    numbers x = (n+a)/4, y = n*(x+c)/a and z = x*y/c are positive integers,
    n*(x+y+c) = 4*x*y and c*z = x*y, so (x, y, z) is a solution. -/
theorem general_family (n a c : Nat) (hn : 2 ≤ n) (ha : 0 < a) (hc : 0 < c)
    (d1 : 4 ∣ n + a)
    (d2 : 4*a ∣ n*(n + a + 4*c))
    (d3 : 16*a*c ∣ n*(n + a)*(n + a + 4*c)) : Solvable n := by
  obtain ⟨x, hx⟩ := d1
  have hx : 4 * x = n + a := by rw [hx, Nat.mul_comm]
  obtain ⟨y, hy⟩ := d2
  have hy : 4 * a * y = n * (n + a + 4*c) := by rw [hy] <;> nr
  obtain ⟨z, hz⟩ := d3
  have hz : 16 * a * c * z = n * (n + a) * (n + a + 4*c) := by rw [hz] <;> nr
  have px : 0 < x := by
    by_cases g : x = 0
    · rw [g, Nat.mul_zero] at hx; omega
    omega
  have pL2 : 0 < n*(n + a + 4*c) := Nat.mul_pos (by omega) (by omega)
  have py : 0 < y := by
    by_cases g : y = 0
    · rw [g, Nat.mul_zero] at hy; omega
    omega
  have pL3 : 0 < n*(n + a)*(n + a + 4*c) :=
    Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  have pz : 0 < z := by
    by_cases g : z = 0
    · rw [g, Nat.mul_zero] at hz; omega
    omega
  -- a*y = n*(x + c)
  have h4 : 4 * (x + c) = n + a + 4*c := by omega
  have hy' : 4 * (a * y) = n * (n + a + 4*c) := by rw [← Nat.mul_assoc, ← hy]
  have hy'' : a * y = n * (x + c) := by
    apply Nat.eq_of_mul_eq_mul_left (n := 4) (by omega)
    have e : 4 * (n * (x + c)) = n * (4 * (x + c)) := by nr
    rw [e, h4]
    exact hy'
  -- c*z = x*y
  have hxz : (4 * x) * (4 * a * y) = (n + a) * (n * (n + a + 4*c)) := by
    rw [hx, hy]
  have expand : (4 * x) * (4 * a * y) = 16 * a * (x * y) := by nr
  have expand2 : (n + a) * (n * (n + a + 4*c)) = n * (n + a) * (n + a + 4*c) := by
    nr
  have hz' : 16 * a * (c * z) = n * (n + a) * (n + a + 4*c) := by
    rw [← Nat.mul_assoc, ← hz]
  have key : 16 * a * (x * y) = 16 * a * (c * z) := by
    rw [← expand, hxz, expand2, ← hz']
  have hcz : c * z = x * y :=
    Nat.eq_of_mul_eq_mul_left (n := 16 * a) (by omega) key.symm
  -- n*(x+y+c) = 4*x*y
  have step1 : 4 * x * y = (n + a) * y := by rw [hx]
  have step2 : (n + a) * y = n * y + a * y := @Nat.add_mul n a y
  have step3 : n * y + a * y = n * y + n * (x + c) := by rw [hy'']
  have step4 : n * y + n * (x + c) = n * (y + (x + c)) := (Nat.mul_add n y (x + c)).symm
  have step5 : y + (x + c) = x + y + c := by omega
  have hK : n * (x + y + c) = 4 * x * y := by
    rw [step1, step2, step3, step4, step5]
  exact ⟨x, y, z, px, py, pz, master n x y c z px py hK hcz⟩

/-! ## Residue certificates -/

/-- The twelve master pairs (a, c). -/
def fams : List (Nat × Nat) :=
  [(3, 5), (3, 11), (7, 1), (7, 2), (7, 4), (7, 5), (7, 10), (7, 20),
   (11, 1), (11, 3), (11, 5), (11, 15)]

/-- The residual classes modulo 9240. -/
def residualClasses : List Nat :=
  [1, 169, 289, 361, 529, 841, 961, 1201, 1369, 1681, 1849, 2041, 2209, 2521,
   2641, 2689, 2809, 3361, 3481, 3529, 3721, 4321, 4489, 5041, 5161, 5329, 5569,
   6001, 6169, 6241, 6889, 7561, 7681, 7921, 8089, 8761]

/-- The certificate of the pair (a, c) at the residue r of the period 73920:
    the pair is admissible, its period divides 73920, and the three
    divisibility conditions hold at r. -/
abbrev Valid (a c r : Nat) : Prop :=
  0 < a ∧ 0 < c ∧ 4 * a ∣ 73920 ∧ 16 * a * c ∣ 73920 ∧
  (r + a) % 4 = 0 ∧ (r * (r + a + 4 * c)) % (4 * a) = 0 ∧
  (r * (r + a) * (r + a + 4 * c)) % (16 * a * c) = 0

/-- A residue is covered when one of the twelve pairs carries a certificate. -/
def Covers (r : Nat) : Bool := fams.any (fun p => decide (Valid p.1 p.2 r))

/-- Residues agree with their representatives modulo every divisor of the
    period. -/
theorem mod_residue (n r D : Nat) (hD : D ∣ 73920) (h : n % 73920 = r) :
    n % D = r % D := by
  have e := Nat.mod_mod_of_dvd (c := D) (b := 73920) n hD
  rw [h] at e
  exact e.symm

theorem residue_add (n r a D : Nat) (h : n % D = r % D) :
    (n + a) % D = (r + a) % D := by
  rw [Nat.add_mod n a D, Nat.add_mod r a D, h]

theorem residue_mul (n r s t D : Nat) (h1 : n % D = r % D) (h2 : s % D = t % D) :
    (n * s) % D = (r * t) % D := by
  rw [Nat.mul_mod n s D, Nat.mul_mod r t D, h1, h2]

/-- From a certificate at the residue r the three divisibility conditions
    hold for every n with residue r modulo the period. -/
theorem bridge (n r a c : Nat) (hn : 2 ≤ n) (hr : n % 73920 = r) (hv : Valid a c r) :
    Solvable n := by
  obtain ⟨ha, hc, hD2, hD3, h1, h2, h3⟩ := hv
  have m0 : n % 4 = r % 4 := mod_residue n r 4 (by decide) hr
  have m1 : n % (4 * a) = r % (4 * a) := mod_residue n r (4 * a) hD2 hr
  have m2 : n % (16 * a * c) = r % (16 * a * c) := mod_residue n r (16 * a * c) hD3 hr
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
  have d3 : 16 * a * c ∣ n * (n + a) * (n + a + 4 * c) := by
    apply Nat.dvd_of_mod_eq_zero
    have f1 : (n + a) % (16 * a * c) = (r + a) % (16 * a * c) :=
      residue_add n r a (16 * a * c) m2
    have f2 : (n + a + 4 * c) % (16 * a * c) = (r + a + 4 * c) % (16 * a * c) :=
      residue_add (n + a) (r + a) (4 * c) (16 * a * c) f1
    have f3 : (n * (n + a)) % (16 * a * c) = (r * (r + a)) % (16 * a * c) :=
      residue_mul n r (n + a) (r + a) (16 * a * c) m2 f1
    have f4 : n * (n + a) * (n + a + 4 * c) % (16 * a * c)
        = r * (r + a) * (r + a + 4 * c) % (16 * a * c) :=
      residue_mul (n * (n + a)) (r * (r + a)) (n + a + 4 * c) (r + a + 4 * c)
        (16 * a * c) f3 f2
    rw [f4]
    exact h3
  exact general_family n a c hn ha hc d1 d2 d3

/-! ## The enumeration of the period -/

/-- Every integer one mod twenty four is covered by one of the twelve pairs
    or has its residue modulo 9240 among the thirty six residual classes.
    The period 73920 is scanned in blocks of 250. -/
set_option maxRecDepth 40000 in
theorem enum : ∀ k < 296, ∀ r < 250, (k * 250 + r) % 24 = 1 →
    Covers (k * 250 + r) = true ∨ (k * 250 + r) % 9240 ∈ residualClasses := by
  decide

/-! ## The reduction -/

/-- The uniform cover. Every n at least two whose residue modulo 9240 is not
    one of the thirty six residual classes is solvable. -/
theorem reduce_mod9240 (n : Nat) (hn : 2 ≤ n)
    (h : n % 9240 ∉ residualClasses) : Solvable n := by
  by_cases h24 : n % 24 = 1
  · obtain ⟨r, hr⟩ : ∃ r, n % 73920 = r := ⟨n % 73920, rfl⟩
    have hr24 : r % 24 = 1 := by omega
    have hk : r / 250 < 296 := by omega
    have heq : r / 250 * 250 + r % 250 = r := by omega
    have key := enum (r / 250) hk (r % 250) (Nat.mod_lt r (by decide))
      (by rw [heq]; exact hr24)
    rw [heq] at key
    rcases key with hcov | hres
    · unfold Covers at hcov
      obtain ⟨p, _, hd⟩ := List.any_eq_true.mp hcov
      have hv : Valid p.1 p.2 r := of_decide_eq_true hd
      exact bridge n r p.1 p.2 hn hr hv
    · exfalso
      apply h
      have e : n % 9240 = r % 9240 := by omega
      rw [e]
      exact hres
  · exact solv_non1mod24 n hn h24

/-- Every residual class modulo 9240 reduces to one of the six classes
    1, 121, 169, 289, 361, 529 modulo 840. -/
set_option maxRecDepth 40000 in
theorem residual_mod840 : ∀ k < 19, ∀ r < 500, (k * 500 + r) % 9240 ∈ residualClasses →
    (k * 500 + r) % 840 ∈ [1, 121, 169, 289, 361, 529] := by
  decide

/-- The classical shape. Every n at least two that is not congruent to
    1, 121, 169, 289, 361, 529 modulo 840 is solvable. -/
theorem reduce_mod840 (n : Nat) (hn : 2 ≤ n)
    (h : n % 840 ∉ [1, 121, 169, 289, 361, 529]) : Solvable n := by
  by_cases hres : n % 9240 ∈ residualClasses
  · exfalso
    apply h
    have hk : n % 9240 / 500 < 19 := by omega
    have heq : n % 9240 / 500 * 500 + n % 9240 % 500 = n % 9240 := by omega
    have key := residual_mod840 (n % 9240 / 500) hk (n % 9240 % 500)
      (Nat.mod_lt _ (by decide)) (by rw [heq, Nat.mod_mod]; exact hres)
    rw [heq] at key
    have e : n % 840 = n % 9240 % 840 := by omega
    rw [e]
    exact key
  · exact reduce_mod9240 n hn hres

/-- A least counterexample is a prime p one mod twenty four whose residue
    modulo 9240 is one of the thirty six residual classes. -/
theorem least_reduce_mod9240 (n : Nat) (hn : 2 ≤ n) (h : ¬ Solvable n)
    (hmin : ∀ m, 2 ≤ m → m < n → Solvable m) :
    n % 24 = 1 ∧ n % 9240 ∈ residualClasses ∧
      ∀ a b, 2 ≤ a → 2 ≤ b → a * b ≠ n :=
  ⟨(least_reduce n hn h hmin).1, Classical.byContradiction (fun hc => h (reduce_mod9240 n hn hc)),
    (least_reduce n hn h hmin).2⟩

#print axioms general_family
#print axioms mod_residue
#print axioms bridge
#print axioms enum
#print axioms reduce_mod9240
#print axioms residual_mod840
#print axioms reduce_mod840
#print axioms least_reduce_mod9240

end Nine.Cover
