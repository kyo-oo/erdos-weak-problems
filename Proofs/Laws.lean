import Proofs.Cover
import Proofs.Layers

/- Four over n: laws obtained by combining the modules.

   Straus.lean proves that a least counterexample is one mod twenty four
   and admits no factorization into two factors at least two. Prime.lean
   defines primality (Prime1) and proves Euclid's lemma. Layers.lean proves
   that a solvable layer of a prime one mod four carries a prime three mod
   four. Cover.lean proves the uniform cover modulo 9240. Combined:

   - a least counterexample is prime in the sense of Prime1;
   - every divisor at least two of a counterexample has its residue modulo
     9240 among the thirty six residual classes, hence modulo 840 among
     1, 121, 169, 289, 361, 529;
   - the free layer law: if a number a three mod four divides n*(n+4), then
     every n one mod four is solved by the layer c = 1, with no divisibility
     condition left to check;
   - the layer-one criterion: for a prime p one mod four, the layer equation
     p*(x+y+1) = 4*x*y has a positive solution if and only if p + 4 has a
     prime divisor three mod four;
   - the profile of a least counterexample: prime, one mod twenty four,
     residual modulo 9240, and p + 4 has no prime divisor three mod four.

   Every statement is unconditional. Lean core only. -/
namespace Nine.Laws
open Nine.Fractions Nine.Straus Nine.Cover Nine.Prime Nine.Layers

set_option maxHeartbeats 1600000

/-- Ring-normalization over Nat with core lemmas only. -/
macro "nr" : tactic =>
  `(tactic| simp [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc, Nat.mul_add,
                 Nat.add_mul, Nat.mul_one, Nat.one_mul, Nat.add_comm,
                 Nat.add_left_comm, Nat.add_assoc])

/-! ## A least counterexample is prime -/

/-- A least counterexample is prime in the sense of Prime1. -/
theorem least_prime1 (n : Nat) (hn : 2 ≤ n) (h : ¬ Solvable n)
    (hmin : ∀ m, 2 ≤ m → m < n → Solvable m) : Prime1 n := by
  refine ⟨hn, ?_⟩
  intro m hm
  obtain ⟨k, hk⟩ := hm
  by_cases h2 : 2 ≤ m
  · have hk1 : k = 1 := by
      by_cases hk2 : 2 ≤ k
      · have hkm : k * m = n := by rw [hk, Nat.mul_comm]
        exact absurd hkm ((least_reduce n hn h hmin).2 k m hk2 h2)
      · by_cases hk0 : k = 0
        · rw [hk0, Nat.mul_zero] at hk; omega
        · omega
    rw [hk1, Nat.mul_one] at hk
    exact Or.inr hk.symm
  · by_cases hm0 : m = 0
    · rw [hm0, Nat.zero_mul] at hk; omega
    · omega

/-! ## Divisors of a counterexample -/

/-- Every divisor at least two of a counterexample has its residue modulo
    9240 among the thirty six residual classes. -/
theorem hard_reduce_mod9240 (n q : Nat) (hn : 2 ≤ n) (h : ¬ Solvable n)
    (hq1 : q ∣ n) (hq2 : 2 ≤ q) : q % 9240 ∈ residualClasses := by
  by_cases hc : q % 9240 ∈ residualClasses
  · exact hc
  · have hs : Solvable q := reduce_mod9240 q hq2 hc
    obtain ⟨k, hk⟩ := hq1
    have pk : 0 < k := by
      by_cases g : k = 0
      · rw [g, Nat.mul_zero] at hk; omega
      omega
    have hscaled : Solvable n := by
      rw [hk]
      exact scale_solvable q k (by omega) pk hs
    exact absurd hscaled h

/-- A residual integer modulo 9240 reduces to one of the six classes
    modulo 840. -/
theorem residual_six (m : Nat) (hm : m % 9240 ∈ residualClasses) :
    m % 840 ∈ [1, 121, 169, 289, 361, 529] := by
  have hk : m % 9240 / 500 < 19 := by omega
  have heq : m % 9240 / 500 * 500 + m % 9240 % 500 = m % 9240 := by omega
  have key := residual_mod840 (m % 9240 / 500) hk (m % 9240 % 500)
    (Nat.mod_lt _ (by decide)) (by rw [heq, Nat.mod_mod]; exact hm)
  rw [heq] at key
  have e : m % 840 = m % 9240 % 840 := by omega
  rw [e]
  exact key

/-- Every divisor at least two of a counterexample is one of the six
    classes 1, 121, 169, 289, 361, 529 modulo 840. -/
theorem hard_reduce_six (n q : Nat) (hn : 2 ≤ n) (h : ¬ Solvable n)
    (hq1 : q ∣ n) (hq2 : 2 ≤ q) : q % 840 ∈ [1, 121, 169, 289, 361, 529] :=
  residual_six q (hard_reduce_mod9240 n q hn h hq1 hq2)

/-! ## The free layer -/

/-- Solvability of the layer c: positive x and y with p*(x+y+c) = 4*x*y. -/
def LayerSol (p c : Nat) : Prop := ∃ x y, 0 < x ∧ 0 < y ∧ p*(x+y+c) = 4*x*y

theorem prime1_two : Prime1 2 := by
  refine ⟨by omega, ?_⟩
  intro m hm
  have hle : m ≤ 2 := dvd_le m 2 (by omega) hm
  obtain ⟨k, hk⟩ := hm
  have h0 : m ≠ 0 := by
    intro g
    rw [g, Nat.zero_mul] at hk
    omega
  omega

/-- An odd number dividing a double divides the number itself. -/
theorem odd_dvd_two_mul (a m : Nat) (h2 : a % 2 = 1) (h : a ∣ 2*m) : a ∣ m := by
  obtain ⟨k, hk⟩ := h
  have hd : 2 ∣ a * k := by
    rw [← hk]
    exact Nat.dvd_mul_right 2 m
  have hk2 : 2 ∣ k := by
    rcases prime_dvd_mul 2 prime1_two a k hd with ha2 | hk2
    · obtain ⟨t, ht⟩ := ha2
      omega
    · exact hk2
  obtain ⟨t, ht⟩ := hk2
  rw [ht] at hk
  have hk' : 2 * m = 2 * (a * t) := by rw [hk] <;> nr
  exact ⟨t, Nat.eq_of_mul_eq_mul_left (n := 2) (by omega) hk'⟩

/-- The free layer law. If a three mod four divides n*(n+4), then every n at
    least two one mod four carries a solution of the layer equation with
    c = 1: x = (n+a)/4 and y = n*(x+1)/a. No divisibility condition on a
    remains. -/
theorem free_layer (n a : Nat) (hn : 2 ≤ n) (h4 : n % 4 = 1) (ha : a % 4 = 3)
    (hd : a ∣ n*(n+4)) : LayerSol n 1 := by
  have h2 : a % 2 = 1 := by omega
  obtain ⟨x, hx⟩ : 4 ∣ n + a := ⟨(n+a)/4, by omega⟩
  have hx' : 4 * x = n + a := hx.symm
  obtain ⟨b, hb⟩ := hd
  have step : 4 * (n * (x+1)) = a * (b + n) := by
    have e1 : 4 * (n * (x+1)) = n * (4*x + 4) := by nr
    have e2 : n * (4*x + 4) = n * (n + a + 4) := by rw [hx']
    have e3 : n * (n + a + 4) = n*(n+4) + n*a := by nr
    have e4 : n*(n+4) + n*a = a*b + n*a := by rw [hb]
    have e5 : a*b + n*a = a*(b + n) := by nr
    omega
  have d1 : a ∣ 4 * (n * (x+1)) := by
    rw [step]
    exact Nat.dvd_mul_right a (b + n)
  have e6 : 4 * (n * (x+1)) = 2 * (2 * (n * (x+1))) := by omega
  rw [e6] at d1
  have d2 : a ∣ 2 * (n * (x+1)) := odd_dvd_two_mul a (2 * (n * (x+1))) h2 d1
  have d3 : a ∣ n * (x+1) := odd_dvd_two_mul a (n * (x+1)) h2 d2
  obtain ⟨y, hy⟩ := d3
  have hy' : a * y = n * (x+1) := hy.symm
  have pxy : 0 < n * (x+1) := Nat.mul_pos (by omega) (by omega)
  refine ⟨x, y, ?_, ?_, ?_⟩
  · omega
  · by_cases g : y = 0
    · rw [g, Nat.mul_zero] at hy'; omega
    · omega
  · have s1 : 4*x*y = (n + a)*y := by rw [hx']
    have s2 : (n + a)*y = n*y + a*y := @Nat.add_mul n a y
    have s3 : n*y + a*y = n*y + n*(x+1) := by rw [hy']
    have s4 : n*y + n*(x+1) = n*(y + (x+1)) := (Nat.mul_add n y (x+1)).symm
    have s5 : y + (x+1) = x + y + 1 := by omega
    rw [s1, s2, s3, s4, s5]

/-- A solution of the free layer is a solution. -/
theorem layer_one_solvable {p : Nat} (h : LayerSol p 1) : Solvable p := by
  obtain ⟨x, y, hx, hy, he⟩ := h
  exact ⟨x, y, x*y, hx, hy, Nat.mul_pos hx hy,
    master p x y 1 (x*y) hx hy he (Nat.one_mul _)⟩

/-- The layer-one criterion. For a prime p one mod four the layer equation
    p*(x+y+1) = 4*x*y has a positive solution exactly when p + 4 has a
    prime divisor three mod four. -/
theorem layer_one_iff (p : Nat) (hp : Prime1 p) (h4 : p % 4 = 1) :
    LayerSol p 1 ↔ ∃ q, Prime1 q ∧ q % 4 = 3 ∧ q ∣ p + 4 := by
  constructor
  · intro h
    obtain ⟨x, y, hx, hy, he⟩ := h
    simpa [Nat.mul_one] using layer_3mod4 p 1 x y hp h4 (by omega) hx hy he
  · rintro ⟨q, hq, hq4, hd⟩
    have hd' : q ∣ p*(p+4) := Nat.dvd_trans hd (Nat.dvd_mul_left (p + 4) p)
    exact free_layer p q hp.1 h4 hq4 hd'

/-- The profile of a least counterexample: prime, one mod twenty four, in
    the six classes modulo 840 and the thirty six classes modulo 9240, and
    its layer p + 4 has no prime divisor three mod four. -/
theorem least_profile (n : Nat) (hn : 2 ≤ n) (h : ¬ Solvable n)
    (hmin : ∀ m, 2 ≤ m → m < n → Solvable m) :
    Prime1 n ∧ n % 24 = 1 ∧ n % 840 ∈ [1, 121, 169, 289, 361, 529] ∧
      n % 9240 ∈ residualClasses ∧
      ∀ q, Prime1 q → q % 4 = 3 → q ∣ n + 4 → False := by
  have hp : Prime1 n := least_prime1 n hn h hmin
  have h24 : n % 24 = 1 := (least_reduce n hn h hmin).1
  have hres : n % 9240 ∈ residualClasses := (least_reduce_mod9240 n hn h hmin).2.1
  refine ⟨hp, h24, residual_six n hres, hres, ?_⟩
  intro q hq hq4 hd
  have h4 : n % 4 = 1 := by omega
  have h1 : LayerSol n 1 := (layer_one_iff n hp h4).mpr ⟨q, hq, hq4, hd⟩
  exact h (layer_one_solvable h1)

#print axioms least_prime1
#print axioms hard_reduce_mod9240
#print axioms residual_six
#print axioms hard_reduce_six
#print axioms prime1_two
#print axioms odd_dvd_two_mul
#print axioms free_layer
#print axioms layer_one_solvable
#print axioms layer_one_iff
#print axioms least_profile

end Nine.Laws
