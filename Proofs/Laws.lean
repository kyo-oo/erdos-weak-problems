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

/-! ## The congruent divisor law -/

/-- If c divides a*u and a*u + u, then c divides u. -/
theorem dvd_of_dvd_add (c a u : Nat) (h : c ∣ a*u) (h' : c ∣ a*u + u) : c ∣ u := by
  apply Nat.dvd_of_mod_eq_zero
  have e1 : (a*u + u) % c = 0 := Nat.mod_eq_zero_of_dvd h'
  have e2 : (a*u + u) % c = ((a*u) % c + u % c) % c := Nat.add_mod (a*u) u c
  have e3 : (a*u) % c = 0 := Nat.mod_eq_zero_of_dvd h
  rw [e2, e3, Nat.zero_add, Nat.mod_mod] at e1
  exact e1

/-- The congruent divisor law, core form. If n = 8v + 1, c divides 4*n*v*v,
    a + 1 is a multiple of 4c and a divides n + 4c, then n is solvable:
    x = (n+a)/4 and y = n*(x+c)/a are integers and c divides their product.
    No primality is used. -/
theorem congruent_divisor (n a c k v : Nat) (hn : 2 ≤ n) (hv : n = 8*v + 1)
    (hk : a + 1 = 4 * c * k) (hc : c ∣ 4*n*v*v) (hd : a ∣ n + 4*c) : Solvable n := by
  obtain ⟨u, hu⟩ : ∃ u, c * k = u := ⟨_, rfl⟩
  have hk' : a + 1 = 4 * u := by rw [hk]; rw [← hu]; nr
  by_cases hc0 : c = 0
  · rw [hc0, Nat.zero_mul] at hu
    rw [← hu] at hk'
    omega
  have h1 : n + a + 1 = 8*v + 1 + 4*u := by rw [← hk']; omega
  have h2 : 4 * (2*v + u) = 8*v + 4*u := by nr
  have hx : n + a = 4 * (2*v + u) := by rw [h2]; omega
  obtain ⟨x, hx'⟩ : 4 ∣ n + a := ⟨_, hx⟩
  have hxe : x = 2*v + u := by omega
  obtain ⟨m, hm⟩ := hd
  have e : 4 * (u * m) = 8*v + 4*c + 1 + m := by
    have g1 : (a + 1) * m = (4 * u) * m := by rw [hk']
    have g2 : (4 * u) * m = 4 * (u * m) := by nr
    have g3 : (a + 1) * m = a * m + m := by rw [Nat.add_mul, Nat.one_mul]
    have g4 : a * m = n + 4 * c := hm.symm
    omega
  have e' : (u * m) * 4 = m + 1 + (2*v + c) * 4 := by
    have g5 : (u * m) * 4 = 4 * (u * m) := by nr
    rw [g5, e]; omega
  have hm4 : (m + 1) % 4 = 0 := by
    have r1 : (m + 1 + (2*v + c) * 4) % 4
        = ((m + 1) % 4 + ((2*v + c) * 4) % 4) % 4 := Nat.add_mod (m + 1) ((2*v + c) * 4) 4
    rw [Nat.mul_mod_left (2*v + c) 4] at r1
    simp only [Nat.add_zero, Nat.mod_mod] at r1
    rw [← r1, ← e', Nat.mul_mod_left (u * m) 4]
  obtain ⟨t, ht⟩ : 4 ∣ m + 1 := Nat.dvd_of_mod_eq_zero hm4
  have e2 : n + a + 4 * c = a * (m + 1) := by
    have r1 : n + a + 4 * c = (n + 4 * c) + a := by omega
    rw [r1, hm]; nr
  -- a*y = n*(x+c)
  have ey : 4 * (n * (x + c)) = a * (n * (m + 1)) := by
    have q1 : 4 * (n * (x + c)) = n * (4 * x + 4 * c) := by nr
    have q2 : n * (4 * x + 4 * c) = n * (n + a + 4 * c) := by rw [← hx']
    have q3 : n * (n + a + 4 * c) = n * (a * (m + 1)) := by rw [e2]
    have q4 : n * (a * (m + 1)) = a * (n * (m + 1)) := by nr
    omega
  have hodd : a % 2 = 1 := by omega
  have dy1 : a ∣ 4 * (n * (x + c)) := by
    rw [ey]
    exact Nat.dvd_mul_right a (n * (m + 1))
  have e6 : 4 * (n * (x + c)) = 2 * (2 * (n * (x + c))) := by omega
  rw [e6] at dy1
  have dy2 : a ∣ 2 * (n * (x + c)) := odd_dvd_two_mul a (2 * (n * (x + c))) hodd dy1
  have dy : a ∣ n * (x + c) := odd_dvd_two_mul a (n * (x + c)) hodd dy2
  obtain ⟨y, hy⟩ := dy
  have hy' : a * y = n * (x + c) := hy.symm
  -- c divides x*y
  have eN : a * (x * y) = x * n * (x + c) := by
    have r1 : a * (x * y) = x * (a * y) := by nr
    rw [r1, hy'] <;> nr
  have hxx : x + c = 2*v + (u + c) := by omega
  have hP : (2*v + u) * (2*v + (u + c))
      = 4*v*v + 2*v*u + 2*v*u + u*u + u*c + 2*v*c := by nr
  have stepA : x * n * (x + c) = n * ((2*v + u) * (2*v + (u + c))) := by
    have a1 : x * n * (x + c) = n * x * (x + c) := by rw [Nat.mul_comm x n]
    have a2 : n * x * (x + c) = n * (x * (x + c)) := Nat.mul_assoc n x (x + c)
    rw [a1, a2, hxx, hxe]
  have stepB : n * ((2*v + u) * (2*v + (u + c)))
      = n * (4*v*v + 2*v*u + 2*v*u + u*u + u*c + 2*v*c) := by rw [hP]
  have stepC : n * (4*v*v + 2*v*u + 2*v*u + u*u + u*c + 2*v*c)
      = 4*n*v*v + c * (n * (2*v*k + 2*v*k + c*k*k + c*k + 2*v)) := by
    rw [← hu] <;> nr
  have eN2 : x * n * (x + c)
      = 4*n*v*v + c * (n * (2*v*k + 2*v*k + c*k*k + c*k + 2*v)) := by
    rw [stepA, stepB, stepC]
  have dN : c ∣ x * n * (x + c) := by
    rw [eN2]
    exact Nat.dvd_add hc (Nat.dvd_mul_right c _)
  have dxy : c ∣ x * y := by
    refine dvd_of_dvd_add c a (x * y) (by rw [eN]; exact dN) ?_
    have r1 : a * (x * y) + x * y = (a + 1) * (x * y) := by rw [Nat.add_mul, Nat.one_mul]
    have r2 : (a + 1) * (x * y) = 4 * (c * k) * (x * y) := by rw [hk] <;> nr
    have r3 : 4 * (c*k) * (x * y) = c * (4 * k * (x * y)) := by nr
    rw [r1, r2, r3]
    exact Nat.dvd_mul_right c _
  obtain ⟨z, hz⟩ := dxy
  have hz' : c * z = x * y := hz.symm
  have px : 0 < x := by omega
  have pnx : 0 < n * (x + c) := Nat.mul_pos (by omega) (by omega)
  have py : 0 < y := by
    by_cases g : y = 0
    · rw [g, Nat.mul_zero] at hy'; omega
    · omega
  have pxy : 0 < x * y := Nat.mul_pos px py
  have pz : 0 < z := by
    by_cases g : z = 0
    · rw [g, Nat.mul_zero] at hz'; omega
    · omega
  have s1 : 4 * x * y = (n + a) * y := by rw [hx']
  have s2 : (n + a) * y = n * y + a * y := @Nat.add_mul n a y
  have s3 : n * y + a * y = n * y + n * (x + c) := by rw [hy']
  have s4 : n * y + n * (x + c) = n * (y + (x + c)) := (Nat.mul_add n y (x + c)).symm
  have s5 : y + (x + c) = x + y + c := by omega
  have hK : n * (x + y + c) = 4 * x * y := by rw [s1, s2, s3, s4, s5]
  exact ⟨x, y, z, px, py, pz, master n x y c z px py hK hz'⟩

/-- The congruent divisor law. For n one mod twenty four and c dividing
    thirty six: if a + 1 is a multiple of 4c and a divides n + 4c, then n is
    solvable. -/
theorem layer_law (n a c : Nat) (hn : 2 ≤ n) (h24 : n % 24 = 1) (hc : c ∣ 36)
    (hk : ∃ k, a + 1 = 4 * c * k) (hd : a ∣ n + 4 * c) : Solvable n := by
  obtain ⟨v, hv⟩ : ∃ v, n = 8*v + 1 := ⟨(n-1)/8, by omega⟩
  obtain ⟨w, hw⟩ : ∃ w, v = 3*w := ⟨v/3, by omega⟩
  obtain ⟨k, hk⟩ := hk
  refine congruent_divisor n a c k v hn hv hk ?_ hd
  have e : 4*n*v*v = 36 * (n*w*w) := by rw [hw] <;> nr
  rw [e]
  exact Nat.dvd_trans hc (Nat.dvd_mul_right 36 (n*w*w))

/-- The residue form of the congruent divisor law: a congruent to minus
    one modulo 4c, dividing the layer n + 4c, solves n. -/
theorem layer_law_residue (n a c : Nat) (hn : 2 ≤ n) (h24 : n % 24 = 1)
    (hc : c ∣ 36) (ha : a % (4*c) = 4*c - 1) (hd : a ∣ n + 4 * c) : Solvable n := by
  have hmd : a % (4*c) + (4*c) * (a / (4*c)) = a := Nat.mod_add_div a (4*c)
  rw [ha] at hmd
  refine layer_law n a c hn h24 hc ⟨a / (4*c) + 1, ?_⟩ hd
  have e : a + 1 = (4*c) * (a / (4*c)) + 4*c := by
    have hc1 : 1 ≤ c := by
      obtain ⟨d, hd'⟩ := hc
      by_cases g : c = 0
      · rw [g, Nat.zero_mul] at hd'; omega
      · omega
    omega
  rw [e] <;> nr

/-- The second layer: a divisor of n + 8 congruent to seven mod eight
    solves every n one mod twenty four. -/
theorem layer_two (n a : Nat) (hn : 2 ≤ n) (h24 : n % 24 = 1) (ha : a % 8 = 7)
    (hd : a ∣ n + 8) : Solvable n :=
  layer_law_residue n a 2 hn h24 (by decide) (by simpa using ha) (by simpa using hd)

/-- The third layer: a divisor of n + 12 congruent to eleven mod twelve
    solves every n one mod twenty four. -/
theorem layer_three (n a : Nat) (hn : 2 ≤ n) (h24 : n % 24 = 1) (ha : a % 12 = 11)
    (hd : a ∣ n + 12) : Solvable n :=
  layer_law_residue n a 3 hn h24 (by decide) (by simpa using ha) (by simpa using hd)

/-! ## The odd layer law -/

/-- The odd layer law. For n one mod four, an odd layer c and a three mod
    four: if c divides n + a and a divides n + 4c, then n is solvable. The
    congruence links a to n itself, so no restriction on c remains. -/
theorem layer_odd (n a c : Nat) (hn : 2 ≤ n) (h4 : n % 4 = 1) (hc : c % 2 = 1)
    (ha : a % 4 = 3) (hca : c ∣ n + a) (hd : a ∣ n + 4*c) : Solvable n := by
  obtain ⟨x, hx'⟩ : 4 ∣ n + a := ⟨(n + a) / 4, by omega⟩
  obtain ⟨m, hm⟩ := hd
  obtain ⟨s, hs⟩ := hca
  have hna : (n + a) % 4 = 0 := by omega
  have hmod : (a * (m + 1)) % 4 = 0 := by
    have r1 : a * (m + 1) = (n + a) + 4 * c := by
      have r1a : a * (m + 1) = a * m + a := by rw [Nat.mul_add, Nat.mul_one]
      rw [r1a, ← hm]; omega
    rw [r1, Nat.add_mod, hna, Nat.mul_mod_right 4 c, Nat.add_zero, Nat.zero_mod]
  have hmul : (a * (m + 1)) % 4 = (a % 4 * ((m + 1) % 4)) % 4 := Nat.mul_mod a (m + 1) 4
  rw [ha] at hmul
  have hm4 : (m + 1) % 4 = 0 := by omega
  obtain ⟨t, ht⟩ : 4 ∣ m + 1 := Nat.dvd_of_mod_eq_zero hm4
  have e2 : n + a + 4 * c = a * (m + 1) := by
    have r1 : n + a + 4 * c = (n + 4 * c) + a := by omega
    rw [r1, hm, Nat.mul_add, Nat.mul_one]
  have e2' : n + a + 4 * c = a * (4 * t) := by rw [e2, ht]
  have d2 : 4 * a ∣ n * (n + a + 4 * c) := ⟨n * t, by rw [e2'] <;> nr⟩
  -- a*y = n*(x+c)
  have ey : 4 * (n * (x + c)) = a * (n * (4 * t)) := by
    have q1 : 4 * (n * (x + c)) = n * ((x + c) * 4) := by nr
    have q2 : (x + c) * 4 = x * 4 + c * 4 := Nat.add_mul x c 4
    have q3 : x * 4 = 4 * x := Nat.mul_comm x 4
    have q5 : x * 4 + c * 4 = (n + a) + 4 * c := by
      rw [q3, ← hx', Nat.mul_comm c 4]
    have q6 : n * ((n + a) + 4 * c) = n * (n + a + 4 * c) := rfl
    have q7 : n * (n + a + 4 * c) = n * (a * (4 * t)) := by rw [e2']
    have q8 : n * (a * (4 * t)) = a * (n * (4 * t)) := by nr
    rw [q1, q2, q5, q7, q8]
  have ha2 : a % 2 = 1 := by omega
  have dy1 : a ∣ 4 * (n * (x + c)) := by
    rw [ey]
    exact Nat.dvd_mul_right a (n * (4 * t))
  have e6 : 4 * (n * (x + c)) = 2 * (2 * (n * (x + c))) := by omega
  rw [e6] at dy1
  have dy2 : a ∣ 2 * (n * (x + c)) := odd_dvd_two_mul a (2 * (n * (x + c))) ha2 dy1
  have dy : a ∣ n * (x + c) := odd_dvd_two_mul a (n * (x + c)) ha2 dy2
  obtain ⟨y, hy⟩ := dy
  have hy' : a * y = n * (x + c) := hy.symm
  -- 16*c divides n*(n+a)*(m+1)
  have hB : n * (n + a) * (m + 1) = 16 * (n * x * t) := by rw [hx', ht] <;> nr
  obtain ⟨N₁, hN₁⟩ : c ∣ n * (n + a) * (m + 1) :=
    ⟨s * n * (m + 1), by rw [hs] <;> nr⟩
  have hc2 : c % 2 = 1 := hc
  have d16 : c ∣ 16 * (n * x * t) := by
    have h : 16 * (n * x * t) = c * N₁ := by omega
    exact ⟨N₁, h⟩
  have e16 : 16 * (n * x * t) = 2 * (8 * (n * x * t)) := by omega
  rw [e16] at d16
  have dc8 : c ∣ 2 * (8 * (n * x * t)) := d16
  have dc4 : c ∣ 8 * (n * x * t) := odd_dvd_two_mul c (8 * (n * x * t)) hc2 dc8
  have e8 : 8 * (n * x * t) = 2 * (4 * (n * x * t)) := by omega
  rw [e8] at dc4
  have dc2 : c ∣ 4 * (n * x * t) := odd_dvd_two_mul c (4 * (n * x * t)) hc2 dc4
  have e4 : 4 * (n * x * t) = 2 * (2 * (n * x * t)) := by omega
  rw [e4] at dc2
  have dc1 : c ∣ 2 * (n * x * t) := odd_dvd_two_mul c (2 * (n * x * t)) hc2 dc2
  have dc0 : c ∣ n * x * t := odd_dvd_two_mul c (n * x * t) hc2 dc1
  obtain ⟨N₃, hN₃⟩ := dc0
  have d3 : 16 * a * c ∣ n * (n + a) * (n + a + 4 * c) := by
    refine ⟨N₃, ?_⟩
    rw [e2']
    have r1 : n * (n + a) * (a * (4 * t)) = a * (n * (n + a) * (4 * t)) := by nr
    rw [r1]
    have r2 : n * (n + a) * (4 * t) = n * (n + a) * (m + 1) := by rw [ht]
    rw [r2, hB, hN₃]
    nr
  exact general_family n a c hn (by omega) (by omega) ⟨x, hx'⟩ d2 d3

/-- The odd layer law for primes in residue form: for a prime-free statement,
    an odd layer c and a divisor a of n + 4c congruent to minus n modulo c
    and to three modulo four solve every n one mod four. -/
theorem layer_odd_residue (n a c : Nat) (hn : 2 ≤ n) (h4 : n % 4 = 1)
    (hc : c % 2 = 1) (ha : a % 4 = 3) (hca : (n + a) % c = 0)
    (hd : a ∣ n + 4 * c) : Solvable n :=
  layer_odd n a c hn h4 hc ha (Nat.dvd_of_mod_eq_zero hca) hd


/-! ## The unified layer law: every layer c = 2^j * c' with c' odd -/

/-- Every power of two is positive. -/
theorem two_pow_pos (j : Nat) : 0 < 2 ^ j := by
  induction j with
  | zero => decide
  | succ k ih =>
    have h2 : (0 : Nat) < 2 := by decide
    rw [Nat.pow_succ]
    exact Nat.mul_pos ih h2

/-- An odd number extracts every power of two from a product. -/
theorem odd_dvd_pow_two_mul {d : Nat} (hd : d % 2 = 1) :
    ∀ k e : Nat, 2 ^ k ∣ d * e → 2 ^ k ∣ e := by
  intro k
  induction k with
  | zero => intro e _; exact Nat.one_dvd _
  | succ k ih =>
    intro e h
    obtain ⟨q, hq⟩ := h
    have hq' : d * e = 2 * (2 ^ k * q) := by rw [Nat.pow_succ] at hq; rw [hq]; nr
    obtain ⟨m, hm⟩ : 2 ∣ d * e := ⟨2 ^ k * q, hq'⟩
    obtain ⟨d₁, hd'⟩ : ∃ d₁, d = 2 * d₁ + 1 := ⟨d / 2, by omega⟩
    have hprod : d * e = 2 * (d₁ * e) + e := by rw [hd', Nat.add_mul, Nat.one_mul] <;> nr
    have key : 2 * (d₁ * e) + e = 2 * m := by rw [← hm, hprod]
    have h2e : e % 2 = 0 := by omega
    obtain ⟨e₁, he₁⟩ : 2 ∣ e := Nat.dvd_of_mod_eq_zero h2e
    have hq'' : d * e₁ = 2 ^ k * q := by
      apply Nat.eq_of_mul_eq_mul_left (n := 2) (by omega)
      rw [← hq', he₁] <;> nr
    obtain ⟨k', hk'⟩ := ih e₁ ⟨q, hq''⟩
    exact ⟨k', by rw [he₁, hk', Nat.pow_succ] <;> nr⟩

/-- A power of two divides every larger power of two. -/
theorem pow_two_dvd_pow_two {k l : Nat} (h : k ≤ l) : 2 ^ k ∣ 2 ^ l := by
  obtain ⟨d, hd⟩ : ∃ d, l = k + d := ⟨l - k, by omega⟩
  rw [hd, Nat.pow_add]
  exact Nat.dvd_mul_right _ _

/-- The kernel table: a square divisible by sixteen rests on a multiple of four. -/
theorem sq16 : ∀ r < 16, r * r % 16 = 0 → r % 4 = 0 := by decide

/-- A square divisible by sixteen rests on a multiple of four. -/
theorem four_of_sq (s : Nat) (h : 16 ∣ s * s) : 4 ∣ s := by
  obtain ⟨m, hm⟩ := h
  have hm16 : s * s % 16 = 0 := by rw [hm]; exact Nat.mul_mod_right 16 m
  rw [Nat.mul_mod s s 16] at hm16
  have h4 : s % 16 % 4 = 0 := sq16 (s % 16) (Nat.mod_lt s (by decide)) hm16
  have h4' : s % 4 = 0 := by
    rw [← Nat.mod_mod_of_dvd (c := 4) (b := 16) s (by decide)]
    exact h4
  exact Nat.dvd_of_mod_eq_zero h4'

/-- The unified layer law. Write the layer as c = 2^j * c' with c' odd. If c'
    divides n * (n + a), a divides n + 4c and the square of n + a carries the
    power 2^(j+4), then n is solvable. At j = 0 this is the odd layer law (the
    power condition is then exactly 4 | n + a); at j = 1 it is the layer two
    law. No congruence is imposed on a. -/
theorem layer_all (n a c j c' : Nat) (hn : 2 ≤ n) (hn2 : n % 2 = 1)
    (hc' : c' % 2 = 1) (hcc : c = 2 ^ j * c') (hca : c' ∣ n * (n + a))
    (hd : a ∣ n + 4 * c) (hv : 2 ^ (j + 4) ∣ (n + a) * (n + a)) : Solvable n := by
  have h16 : 2 ^ (j + 4) = 16 * 2 ^ j := by
    rw [Nat.pow_add]
    exact Nat.mul_comm (2 ^ j) 16
  have h16d : 16 ∣ 2 ^ (j + 4) := by rw [h16]; exact Nat.dvd_mul_right _ _
  have hs4 : 4 ∣ n + a := four_of_sq _ (Nat.dvd_trans h16d hv)
  obtain ⟨x, hx⟩ := hs4
  have ha2 : a % 2 = 1 := by omega
  have hc'1 : 0 < c' := by omega
  have hc : 0 < c := by rw [hcc]; exact Nat.mul_pos (two_pow_pos j) hc'1
  -- a divides n + a + 4c
  obtain ⟨u₀, hu₀⟩ := hd
  have hu : n + a + 4 * c = a * (u₀ + 1) := by
    have e : n + a + 4 * c = (n + 4 * c) + a := by omega
    rw [e, hu₀, Nat.mul_add, Nat.mul_one]
  have h4meq : n + a + 4 * c = 4 * (x + c) := by rw [hx, ← Nat.mul_add]
  have ha4 : a ∣ 4 * (x + c) := ⟨u₀ + 1, by rw [← hu]; exact h4meq.symm⟩
  have step1 : a ∣ 2 * (2 * (x + c)) := by
    have e : 2 * (2 * (x + c)) = 4 * (x + c) := by omega
    rw [e]; exact ha4
  have step2 : a ∣ 2 * (x + c) := odd_dvd_two_mul a (2 * (x + c)) ha2 step1
  have step3 : a ∣ x + c := odd_dvd_two_mul a (x + c) ha2 step2
  obtain ⟨w, hw⟩ := step3
  have hsum : n + a + 4 * c = 4 * a * w := by
    rw [h4meq, hw]
    exact (Nat.mul_assoc 4 a w).symm
  have d1 : 4 ∣ n + a := ⟨x, hx⟩
  have d2 : 4 * a ∣ n * (n + a + 4 * c) := ⟨n * w, by rw [hsum]; nr⟩
  -- the odd part a * c'
  obtain ⟨v, hv'⟩ := hca
  have hW : n * ((n + a) * (n + a + 4 * c)) = a * c' * (v * (u₀ + 1)) := by
    have hW1 : n * ((n + a) * (n + a + 4 * c)) = n * (n + a) * (n + a + 4 * c) := by nr
    have hW2 : n * (n + a) * (n + a + 4 * c) = c' * v * (a * (u₀ + 1)) := by
      rw [hv', hu]
    rw [hW1, hW2]; nr
  -- the power of two
  obtain ⟨p, hp⟩ := hv
  have e2 : (n + a) * (4 * c) = 2 ^ (j + 4) * (x * c') := by rw [hcc, h16, hx]; nr
  have h2W : (n + a) * (n + a + 4 * c) = 2 ^ (j + 4) * (p + x * c') := by
    rw [Nat.mul_add (n + a) (n + a) (4 * c), hp, e2, Nat.mul_add (2 ^ (j + 4)) p (x * c')]
  have hsplit : a * c' * (v * (u₀ + 1)) = 2 ^ (j + 4) * (n * (p + x * c')) := by
    rw [← hW, h2W] <;> nr
  obtain ⟨a₁, ha'⟩ : ∃ a₁, a = 2 * a₁ + 1 := ⟨a / 2, by omega⟩
  have hac'2 : (a * c') % 2 = 1 := by
    have e : a * c' = 2 * (a₁ * c') + c' := by rw [ha', Nat.add_mul, Nat.one_mul] <;> nr
    omega
  obtain ⟨t, ht⟩ := odd_dvd_pow_two_mul (d := a * c') hac'2 (j + 4) (v * (u₀ + 1))
    ⟨n * (p + x * c'), hsplit⟩
  have h16ac : 16 * a * c = a * c' * 2 ^ (j + 4) := by rw [hcc, h16] <;> nr
  have d3 : 16 * a * c ∣ n * (n + a) * (n + a + 4 * c) := by
    refine ⟨t, ?_⟩
    have e : n * (n + a) * (n + a + 4 * c) = n * ((n + a) * (n + a + 4 * c)) := by nr
    rw [e, hW, ht, h16ac] <;> nr
  exact general_family n a c hn (by omega) hc d1 d2 d3

/-- The unified layer law in valuation form. -/
theorem layer_val (n a c j c' K : Nat) (hn : 2 ≤ n) (hn2 : n % 2 = 1)
    (hc' : c' % 2 = 1) (hcc : c = 2 ^ j * c') (hca : c' ∣ n * (n + a))
    (hd : a ∣ n + 4 * c) (hv : 2 ^ K ∣ n + a) (hK : j + 4 ≤ 2 * K) : Solvable n := by
  obtain ⟨u, hu⟩ := hv
  apply layer_all n a c j c' hn hn2 hc' hcc hca hd
  have hp : 2 ^ (2 * K) = 2 ^ K * 2 ^ K := by rw [Nat.two_mul, Nat.pow_add]
  have e : (n + a) * (n + a) = 2 ^ (2 * K) * (u * u) := by rw [hu, hp]; nr
  rw [e]
  exact Nat.dvd_trans (pow_two_dvd_pow_two hK) (Nat.dvd_mul_right _ _)

/-- The even layer law, in its sharpest valuation form: the layer c = 2^j * c'
    with c' odd needs exactly the power 2^((j+5)/2) on n + a. -/
theorem layer_even (n a c j c' : Nat) (hn : 2 ≤ n) (hn2 : n % 2 = 1)
    (hc' : c' % 2 = 1) (hcc : c = 2 ^ j * c') (hca : c' ∣ n + a) (hd : a ∣ n + 4 * c)
    (hv : 2 ^ ((j + 5) / 2) ∣ n + a) : Solvable n :=
  layer_val n a c j c' ((j + 5) / 2) hn hn2 hc' hcc
    (Nat.dvd_trans hca (Nat.dvd_mul_left (n + a) n)) hd hv (by omega)

/-- The low even layers in residue form: for c = 2c' or c = 4c' the power
    condition reduces to n one modulo eight and a seven modulo eight. -/
theorem layer_even_low (n a c c' : Nat) (hn : 2 ≤ n) (h8 : n % 8 = 1) (ha : a % 8 = 7)
    (hc' : c' % 2 = 1) (hcc : c = 2 * c' ∨ c = 4 * c') (hca : c' ∣ n + a)
    (hd : a ∣ n + 4 * c) : Solvable n := by
  have hn2 : n % 2 = 1 := by omega
  have hs8 : (n + a) % 8 = 0 := by omega
  have hv : (2 : Nat) ^ 3 ∣ n + a := by
    rw [show (2 : Nat) ^ 3 = 8 from rfl]; exact Nat.dvd_of_mod_eq_zero hs8
  have hca' : c' ∣ n * (n + a) := Nat.dvd_trans hca (Nat.dvd_mul_left (n + a) n)
  rcases hcc with h2 | h4
  · exact layer_val n a c 1 c' 3 hn hn2 hc' h2 hca' hd hv (by omega)
  · exact layer_val n a c 2 c' 3 hn hn2 hc' h4 hca' hd hv (by omega)

/-! ## The divisor layer law -/

/-- Any layer c dividing x = (n + a)/4, with a three modulo four dividing
    n + 4c, solves every n one modulo four. This extends the odd layer law
    (where c odd divides n + a, hence x) to composite and even layers. -/
theorem layer_divisor (n a c : Nat) (hn : 2 ≤ n) (h4 : n % 4 = 1) (ha : a % 4 = 3)
    (hcx : c ∣ (n + a) / 4) (hd : a ∣ n + 4 * c) : Solvable n := by
  have hs4 : (n + a) % 4 = 0 := by omega
  obtain ⟨x, hx⟩ : 4 ∣ n + a := Nat.dvd_of_mod_eq_zero hs4
  have hxdef : (n + a) / 4 = x := by omega
  have hcx' : c ∣ x := by rw [← hxdef]; exact hcx
  have hc : 0 < c := by
    by_cases h0 : c = 0
    · obtain ⟨x₁, hx₁⟩ := hcx'
      rw [h0, Nat.zero_mul] at hx₁
      rw [hx₁] at hx
      omega
    · omega
  obtain ⟨x₁, hx₁⟩ := hcx'
  have ha2 : a % 2 = 1 := by omega
  obtain ⟨m, hm⟩ := hd
  have hu : n + a + 4 * c = a * (m + 1) := by
    have e : n + a + 4 * c = (n + 4 * c) + a := by omega
    rw [e, hm, Nat.mul_add, Nat.mul_one]
  have h4meq : n + a + 4 * c = 4 * (x + c) := by rw [hx, ← Nat.mul_add]
  have ha4 : a ∣ 4 * (x + c) := ⟨m + 1, by rw [← hu]; exact h4meq.symm⟩
  have step1 : a ∣ 2 * (2 * (x + c)) := by
    have e : 2 * (2 * (x + c)) = 4 * (x + c) := by omega
    rw [e]; exact ha4
  have step2 : a ∣ 2 * (x + c) := odd_dvd_two_mul a (2 * (x + c)) ha2 step1
  have step3 : a ∣ x + c := odd_dvd_two_mul a (x + c) ha2 step2
  obtain ⟨t, ht⟩ := step3
  have hsum : n + a + 4 * c = 4 * a * t := by
    rw [h4meq, ht]
    exact (Nat.mul_assoc 4 a t).symm
  have d1 : 4 ∣ n + a := ⟨x, hx⟩
  have d2 : 4 * a ∣ n * (n + a + 4 * c) := ⟨n * t, by rw [hsum]; nr⟩
  have d3 : 16 * a * c ∣ n * (n + a) * (n + a + 4 * c) := by
    refine ⟨n * x₁ * t, ?_⟩
    have e : n * (n + a) * (n + a + 4 * c) = 16 * a * (n * x * t) := by
      rw [hsum, hx]; nr
    rw [e, hx₁]; nr
  exact general_family n a c hn (by omega) hc d1 d2 d3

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
#print axioms dvd_of_dvd_add
#print axioms congruent_divisor
#print axioms layer_law
#print axioms layer_law_residue
#print axioms layer_two
#print axioms layer_three
#print axioms layer_odd
#print axioms layer_odd_residue
#print axioms two_pow_pos
#print axioms odd_dvd_pow_two_mul
#print axioms pow_two_dvd_pow_two
#print axioms sq16
#print axioms four_of_sq
#print axioms layer_all
#print axioms layer_val
#print axioms layer_even
#print axioms layer_even_low
#print axioms layer_divisor

end Nine.Laws
