import Proofs.Prime

/- The layer shape laws for four over n. New laws:

  - every number at least two has a prime divisor, by descent,
  - a number at least one whose prime divisors are all one mod four
    is itself one mod four,
  - every solvable master layer of a prime one mod four carries a
    prime divisor three mod four,
  - every solvable master layer carries a pair of primes three mod
    four, possibly equal, whose product divides the layer,
  - the shape law: for a prime one mod twenty four every solvable
    layer p + 4*c factors as q1 * q2 * w with both primes three
    mod four,
  - the composite form: every solvable layer of a prime one mod
    twenty four splits into two factors at least three.

  This sharpens the empty prime layer: the layer is not merely
  composite, it must already contain a paired three-mod-four part.
  Lean core only, in the style of Proofs/Prime.lean. -/
namespace Nine.Layers
open Nine.Prime

set_option maxHeartbeats 900000

/-- Ring-normalization over Nat with core lemmas only. -/
macro "nr" : tactic =>
  `(tactic| simp [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc, Nat.mul_add,
                 Nat.add_mul, Nat.mul_one, Nat.one_mul, Nat.add_comm,
                 Nat.add_left_comm, Nat.add_assoc])

/-! ## Descent prerequisites -/

/-- Every number at least two has a prime divisor. -/
theorem prime_div_exists : ∀ n, 2 ≤ n → ∃ q, Prime1 q ∧ q ∣ n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro h2
    by_cases h : ∃ d, 2 ≤ d ∧ d ∣ n ∧ d < n
    · obtain ⟨d, hd2, hdn, hdlt⟩ := h
      obtain ⟨q, hq⟩ := ih d hdlt hd2
      exact ⟨q, hq.1, Nat.dvd_trans hq.2 hdn⟩
    · refine ⟨n, ⟨h2, ?_⟩, ⟨1, (Nat.mul_one n).symm⟩⟩
      intro m hm
      by_cases g : m = 1
      · left; exact g
      · right
        by_cases g2 : m = 0
        · exfalso
          obtain ⟨k, hk⟩ := hm
          rw [g2, Nat.zero_mul] at hk
          omega
        · have hm2 : 2 ≤ m := by omega
          have hn : 0 < n := by omega
          have hmn : m ≤ n := dvd_le m n hn hm
          by_cases g3 : m < n
          · exact absurd ⟨m, hm2, hm, g3⟩ h
          · omega

/-- A number at least one whose prime divisors are all one mod four
    is itself one mod four. -/
theorem one_mod4_all : ∀ n, 1 ≤ n → (∀ q, Prime1 q → q ∣ n → q % 4 = 1) →
    n % 4 = 1 := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro h1 h
    by_cases g : n = 1
    · omega
    · have h2 : 2 ≤ n := by omega
      obtain ⟨q, hq, hqn⟩ := prime_div_exists n h2
      have hq4 : q % 4 = 1 := h q hq hqn
      have q2 : 2 ≤ q := hq.1
      obtain ⟨m, hm⟩ := hqn
      have hm1 : 1 ≤ m := by
        by_cases g0 : m = 0
        · rw [g0, Nat.mul_zero] at hm; omega
        · omega
      have hmlt : m < n := by
        have hle : 2*m ≤ q*m := Nat.mul_le_mul_right m q2
        omega
      have hmall : ∀ r, Prime1 r → r ∣ m → r % 4 = 1 := by
        intro r hr1 hrm
        exact h r hr1 (Nat.dvd_trans hrm ⟨q, hm.trans (Nat.mul_comm q m)⟩)
      have hm4 : m % 4 = 1 := ih m hmlt hm1 hmall
      calc n % 4 = (q * m) % 4 := by rw [hm]
      _ = (q % 4) * (m % 4) % 4 := Nat.mul_mod q m 4
      _ = (1:Nat) * 1 % 4 := by rw [hq4, hm4]
      _ = 1 := rfl

/-- Any number that is three mod four has a prime divisor three
    mod four. -/
theorem exists_3mod4_prime (n : Nat) (h2 : 2 ≤ n) (h4 : n % 4 = 3) :
    ∃ q, Prime1 q ∧ q % 4 = 3 ∧ q ∣ n := by
  by_cases g : ∃ r, Prime1 r ∧ r ∣ n ∧ r % 4 ≠ 1
  · obtain ⟨q, hq, hqn, hq1⟩ := g
    have hqodd : q % 2 = 1 := by
      by_cases g2 : q % 2 = 0
      · exfalso
        have hd2 : (2:Nat) ∣ q := Nat.dvd_of_mod_eq_zero g2
        rcases hq.2 2 hd2 with g3 | g3
        · omega
        · have hqn2 : (2:Nat) ∣ n := by rw [g3]; exact hqn
          have hmod : n % 2 = 0 := Nat.mod_eq_zero_of_dvd hqn2
          omega
      · omega
    have hq3 : q % 4 = 3 := by omega
    exact ⟨q, hq, hq3, hqn⟩
  · exfalso
    have hall : ∀ r, Prime1 r → r ∣ n → r % 4 = 1 := by
      intro r hr1 hr2
      by_cases g2 : r % 4 = 1
      · exact g2
      · exact absurd ⟨r, hr1, hr2, g2⟩ g
    have hfalse : n % 4 = 1 := one_mod4_all n (by omega) hall
    omega

/-- A prime three mod four dividing p*(p+4*c) for p one mod four
    prime divides the layer itself. -/
theorem prime_3mod4_dvd_layer (p q c : Nat) (hp : Prime1 p) (h4 : p % 4 = 1)
    (hq : Prime1 q) (hq4 : q % 4 = 3) (hd : q ∣ p*(p+4*c)) : q ∣ p + 4*c := by
  rcases prime_dvd_mul q hq p (p+4*c) hd with g1 | g2
  · exfalso
    rcases hp.2 q g1 with g3 | g3
    · omega
    · rw [g3] at hq4
      omega
  · exact g2

/-! ## The layer factors -/

/-- The master layer equation forces two factors above p whose
    product is the layer p + 4*c and both of which are three mod
    four. -/
theorem layer_factors (p c x y : Nat) (hp : Prime1 p) (h4 : p % 4 = 1)
    (hc : 1 ≤ c) (hx : 0 < x) (hy : 0 < y)
    (he : p*(x+y+c) = 4*x*y) :
    ∃ D E, 0 < D ∧ 0 < E ∧ D % 4 = 3 ∧ E % 4 = 3 ∧
      D * E = p * (p + 4*c) := by
  have h2p : 2 ≤ p := hp.1
  have pp : 0 < p := by omega
  have hxp : p < 4*x := by
    by_cases g : p < 4*x
    · exact g
    have gx : 4*x ≤ p := by omega
    have le1 : (4*x)*y ≤ p*y := Nat.mul_le_mul_right y gx
    have le2 : p*y < p*(x+y+c) :=
      Nat.mul_lt_mul_of_pos_left (show y < x+y+c by omega) pp
    omega
  have hyp : p < 4*y := by
    by_cases g : p < 4*y
    · exact g
    have gy : 4*y ≤ p := by omega
    have le1 : (4*y)*x ≤ p*x := Nat.mul_le_mul_right x gy
    have le2 : p*x < p*(x+y+c) :=
      Nat.mul_lt_mul_of_pos_left (show x < x+y+c by omega) pp
    have comm : (4*y)*x = 4*x*y := by nr
    omega
  obtain ⟨D, hD⟩ : ∃ D, D + p = 4*x := ⟨4*x - p, by omega⟩
  obtain ⟨E, hE⟩ : ∃ E, E + p = 4*y := ⟨4*y - p, by omega⟩
  have hD3 : D % 4 = 3 := by omega
  have hE3 : E % 4 = 3 := by omega
  have hDE : D*E = p*(p+4*c) := by
    have hL : (D+p)*(E+p) = D*E + D*p + p*E + p*p := by
      rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; try nr
    have h16 : 4*(p*(x+y+c)) = 4*(4*x*y) := congrArg (fun t : Nat => 4*t) he
    have hL1 : 4*(4*x*y) = (4*x)*(4*y) := by nr
    have hL2 : (D+p)*(E+p) = (4*x)*(4*y) := by rw [hD, hE]
    have hdist : 4*(x+y+c) = 4*x + 4*y + 4*c := by
      rw [Nat.mul_add, Nat.mul_add]; try nr
    have hsum : 4*(x+y+c) = D+E+2*p+4*c := by
      rw [← hD, ← hE] at hdist
      omega
    have hR : 4*(p*(x+y+c)) = p*(D+E+2*p+4*c) := by
      have e1 : 4*(p*(x+y+c)) = p*(4*(x+y+c)) := by nr
      rw [e1, hsum]
    have hRexp : p*(D+E+2*p+4*c) = p*D + p*E + 2*(p*p) + 4*(p*c) := by
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_add]; try nr
    have hDp : D*p = p*D := by nr
    have htarget : p*(p+4*c) = p*p + 4*(p*c) := by nr
    omega
  exact ⟨D, E, by omega, by omega, hD3, hE3, hDE⟩

/-! ## The layer shape laws -/

/-- Every solvable master layer of a prime one mod four carries a
    prime divisor three mod four. -/
theorem layer_3mod4 (p c x y : Nat) (hp : Prime1 p) (h4 : p % 4 = 1)
    (hc : 1 ≤ c) (hx : 0 < x) (hy : 0 < y)
    (he : p*(x+y+c) = 4*x*y) :
    ∃ q, Prime1 q ∧ q % 4 = 3 ∧ q ∣ p + 4*c := by
  obtain ⟨D, E, hD0, hE0, hD3, hE3, hDE⟩ :=
    layer_factors p c x y hp h4 hc hx hy he
  have hD2 : 2 ≤ D := by omega
  obtain ⟨q, hq, hq3, hqD⟩ := exists_3mod4_prime D hD2 hD3
  have hDdvd : D ∣ p*(p+4*c) := ⟨E, hDE.symm⟩
  exact ⟨q, hq, hq3, prime_3mod4_dvd_layer p q c hp h4 hq hq3
    (Nat.dvd_trans hqD hDdvd)⟩

/-- Every solvable master layer of a prime one mod four carries a
    pair of primes three mod four, possibly equal, whose product
    divides the layer. -/
theorem layer_pair (p c x y : Nat) (hp : Prime1 p) (h4 : p % 4 = 1)
    (hc : 1 ≤ c) (hx : 0 < x) (hy : 0 < y)
    (he : p*(x+y+c) = 4*x*y) :
    ∃ q1 q2, Prime1 q1 ∧ Prime1 q2 ∧ q1 % 4 = 3 ∧ q2 % 4 = 3 ∧
      q1 * q2 ∣ p + 4*c := by
  obtain ⟨D, E, hD0, hE0, hD3, hE3, hDE⟩ :=
    layer_factors p c x y hp h4 hc hx hy he
  have hD2 : 2 ≤ D := by omega
  have hE2 : 2 ≤ E := by omega
  obtain ⟨q1, hq1, hq13, hq1D⟩ := exists_3mod4_prime D hD2 hD3
  obtain ⟨q2, hq2, hq23, hq2E⟩ := exists_3mod4_prime E hE2 hE3
  have hDdvd : D ∣ p*(p+4*c) := ⟨E, hDE.symm⟩
  have hEdvd : E ∣ p*(p+4*c) :=
    ⟨D, hDE.symm.trans (Nat.mul_comm D E)⟩
  have h1 : q1 ∣ p + 4*c :=
    prime_3mod4_dvd_layer p q1 c hp h4 hq1 hq13 (Nat.dvd_trans hq1D hDdvd)
  have h2 : q2 ∣ p + 4*c :=
    prime_3mod4_dvd_layer p q2 c hp h4 hq2 hq23 (Nat.dvd_trans hq2E hEdvd)
  by_cases g : q1 = q2
  · refine ⟨q1, q1, hq1, hq1, hq13, hq13, ?_⟩
    obtain ⟨d, hd⟩ := hq1D
    rw [← g] at hq2E
    obtain ⟨e, he⟩ := hq2E
    have hqq : q1*q1 ∣ D*E := ⟨d*e, by rw [hd, he]; nr⟩
    have hDEp : q1*q1 ∣ p*(p+4*c) :=
      Nat.dvd_trans hqq ⟨1, by rw [Nat.mul_one]; exact hDE.symm⟩
    obtain ⟨w, hw⟩ := hDEp
    obtain ⟨u, hu⟩ := h1
    have hq1pos : 0 < q1 := by omega
    have rearr : (p*u) * q1 = (w*q1) * q1 := by
      have key : p * (q1 * u) = (q1*q1) * w := by rw [← hu]; exact hw
      have s1 : (p*u)*q1 = p*(q1*u) := by nr
      have s2 : (q1*q1)*w = w*(q1*q1) := by nr
      have s3 : w*(q1*q1) = (w*q1)*q1 := by nr
      omega
    have rearrL : q1 * (p*u) = q1 * (w*q1) := by
      rw [← Nat.mul_comm (p*u) q1, ← Nat.mul_comm (w*q1) q1]
      exact rearr
    have canc : p*u = w*q1 := Nat.eq_of_mul_eq_mul_left hq1pos rearrL
    have q1pu : q1 ∣ p*u := ⟨w, by rw [Nat.mul_comm q1 w]; exact canc⟩
    have q1np : ¬ q1 ∣ p := by
      intro g2
      rcases hp.2 q1 g2 with g3 | g3
      · omega
      · rw [g3] at hq13
        omega
    rcases prime_dvd_mul q1 hq1 p u q1pu with g4 | g5
    · exact absurd g4 q1np
    · obtain ⟨v, hv⟩ := g5
      exact ⟨v, by rw [hu, hv]; nr⟩
  · refine ⟨q1, q2, hq1, hq2, hq13, hq23, ?_⟩
    obtain ⟨m, hm⟩ := h1
    obtain ⟨t, ht⟩ := h2
    have q2m : q2 ∣ q1 * m := ⟨t, by rw [← hm, ht]⟩
    rcases prime_dvd_mul q2 hq2 q1 m q2m with g4 | g5
    · exfalso
      rcases hq1.2 q2 g4 with g6 | g6
      · omega
      · omega
    · obtain ⟨k, hk⟩ := g5
      exact ⟨k, by rw [hm, hk]; nr⟩

/-- The shape law: for a prime one mod twenty four, every solvable
    master layer factors as q1 * q2 * w with both primes three mod
    four. -/
theorem layer_shape (p c x y : Nat) (hp : Prime1 p) (h24 : p % 24 = 1)
    (hc : 1 ≤ c) (hx : 0 < x) (hy : 0 < y)
    (he : p*(x+y+c) = 4*x*y) :
    ∃ q1 q2 w, Prime1 q1 ∧ Prime1 q2 ∧ q1 % 4 = 3 ∧ q2 % 4 = 3 ∧
      p + 4*c = q1 * q2 * w := by
  have h4 : p % 4 = 1 := by omega
  obtain ⟨q1, q2, hq1, hq2, hq13, hq23, hdvd⟩ :=
    layer_pair p c x y hp h4 hc hx hy he
  obtain ⟨w, hw⟩ := hdvd
  exact ⟨q1, q2, w, hq1, hq2, hq13, hq23, by rw [hw]⟩

/-- The composite form: every solvable layer of a prime one mod
    twenty four splits into two factors at least three. -/
theorem layer_composite (p c x y : Nat) (hp : Prime1 p) (h24 : p % 24 = 1)
    (hc : 1 ≤ c) (hx : 0 < x) (hy : 0 < y)
    (he : p*(x+y+c) = 4*x*y) :
    ∃ a b, 3 ≤ a ∧ 3 ≤ b ∧ a * b = p + 4*c := by
  have h4 : p % 4 = 1 := by omega
  obtain ⟨q1, q2, w, hq1, hq2, hq13, hq23, hfac⟩ :=
    layer_shape p c x y hp h24 hc hx hy he
  have q13 : 3 ≤ q1 := by omega
  have q23 : 3 ≤ q2 := by omega
  have w1 : 1 ≤ w := by
    by_cases g : w = 0
    · exfalso
      rw [g, Nat.mul_zero] at hfac
      omega
    · omega
  have q2w : 3 ≤ q2 * w := by
    have hle : 3 * 1 ≤ q2 * w := Nat.mul_le_mul q23 w1
    omega
  exact ⟨q1, q2 * w, q13, q2w, by rw [hfac]; nr⟩

#print axioms prime_div_exists
#print axioms one_mod4_all
#print axioms exists_3mod4_prime
#print axioms prime_3mod4_dvd_layer
#print axioms layer_factors
#print axioms layer_3mod4
#print axioms layer_pair
#print axioms layer_shape
#print axioms layer_composite

end Nine.Layers
