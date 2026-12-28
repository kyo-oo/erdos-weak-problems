import Proofs.Fractions

/- Four over n: uniform families and the reduction to primes one mod twenty
   four. Every statement here is unconditional. New laws:

   - divisor scaling of witnesses (any solution lifts along multiples),
   - the splitting family for n one less than a multiple of four,
   - the divisor-shift family for n five mod twelve,
   - the even-numerator family for n thirteen mod twenty four,
   - the d divides n+1 family (no primality needed),
   - the master identity: from n*(x+y+c) = 4*x*y and c | x*y a solution,
   - the reduction: a counterexample has every divisor one mod twenty four.

   Lean core only, in the style of Proofs/Fractions.lean. -/
namespace Nine.Straus
open Nine.Fractions

set_option maxHeartbeats 1600000

/-! ## Divisor scaling -/

theorem scale (m k a b c : Nat) (h : Equation m a b c) :
    Equation (m*k) (a*k) (b*k) (c*k) := by
  unfold Equation at h ⊢
  have e : 4*(a*k)*(b*k)*(c*k) = k^3*(4*a*b*c) := by grind
  have f : (m*k)*((b*k)*(c*k)+(a*k)*(c*k)+(a*k)*(b*k))
      = k^3*(m*(b*c+a*c+a*b)) := by grind
  grind

theorem scale_solvable (m k : Nat) (p : 0 < m) (q : 0 < k)
    (h : Solvable m) : Solvable (m*k) := by
  obtain ⟨a,b,c,ha,hb,hc,he⟩ := h
  exact ⟨a*k, b*k, c*k,
    Nat.mul_pos ha q, Nat.mul_pos hb q, Nat.mul_pos hc q,
    scale m k a b c he⟩

/-! ## Family: even n -/

theorem solv_even (n : Nat) (h2 : 2 ≤ n) (d : 2 ∣ n) : Solvable n := by
  obtain ⟨k, rfl⟩ := d
  have pk : 0 < k := by omega
  refine ⟨k, 2*k, 2*k, pk, by omega, by omega, ?_⟩
  unfold Equation
  have e1 : 4*k*(2*k)*(2*k) = 16*k*k*k := by grind
  have e2 : (2*k)*((2*k)*(2*k) + k*(2*k) + k*(2*k)) = 16*k*k*k := by grind
  grind

/-! ## Family: three divides n -/

theorem solv_3div (n : Nat) (h2 : 2 ≤ n) (d : 3 ∣ n) : Solvable n := by
  obtain ⟨k, rfl⟩ := d
  have pk : 0 < k := by omega
  refine ⟨k, 2*(3*k), 2*(3*k), pk, by omega, by omega, ?_⟩
  unfold Equation
  have e1 : 4*k*(2*(3*k))*(2*(3*k)) = 48*k*k*k := by grind
  have e2 : (3*k)*((2*(3*k))*(2*(3*k)) + k*(2*(3*k)) + k*(2*(3*k)))
      = 48*k*k*k := by grind
  grind

/-! ## Family: n is three mod four (splitting law) -/

theorem solv_3mod4 (n : Nat) (h2 : 2 ≤ n) (h : n % 4 = 3) : Solvable n := by
  obtain ⟨x, hx⟩ : ∃ x, n + 1 = 4*x := ⟨(n+1)/4, by omega⟩
  have h4x : 4*x = n + 1 := by omega
  have px : 0 < x := by omega
  have pn : 0 < n := by omega
  refine ⟨x, n*x+1, (n*x)*(n*x+1), px, by omega, by omega, ?_⟩
  unfold Equation
  have inner : (n*x)*(n*x+1)*(4*x) = n*((n*x+x)*(n*x+1)) := by
    have LA : (n*x)*(n*x+1)*(4*x) = (n*x+1)*((n*x)*(4*x)) := by grind
    have RB : n*((n*x+x)*(n*x+1)) = (n*x+1)*(n*(n*x+x)) := by grind
    rw [LA, RB]
    have inner2 : (n*x)*(4*x) = n*(n*x+x) := by
      have L4 : (n*x)*(4*x) = (4*x)*(n*x) := by grind
      have R4 : n*(n*x+x) = (n+1)*(n*x) := by grind
      rw [L4, R4]
      exact congrArg (fun t : Nat => t*(n*x)) h4x
    exact congrArg (fun t : Nat => (n*x+1)*t) inner2
  have eL : 4*x*(n*x+1)*((n*x)*(n*x+1))
      = (n*x+1)*((n*x)*(n*x+1)*(4*x)) := by grind
  have eR : n*((n*x+1)*((n*x)*(n*x+1)) + x*((n*x)*(n*x+1)) + x*(n*x+1))
      = (n*x+1)*(n*((n*x+x)*(n*x+1))) := by grind
  rw [eL, eR]
  exact congrArg (fun t : Nat => (n*x+1)*t) inner

/-! ## Family: n is five mod twelve -/

theorem solv_5mod12 (n : Nat) (h : n % 12 = 5) : Solvable n := by
  have h2 : 2 ≤ n := by omega
  obtain ⟨x, hx⟩ : ∃ x, n + 3 = 4*x := ⟨(n+3)/4, by omega⟩
  obtain ⟨y, hy⟩ : ∃ y, n*(n+7) = 12*y := ⟨n*(n+7)/12, by omega⟩
  have h4x : 4*x = n + 3 := by omega
  have h12y : 12*y = n*(n+7) := by omega
  have px : 0 < x := by omega
  have py : 0 < y := by
    have h0 : 0 < n*(n+7) := Nat.mul_pos (by omega) (by omega)
    omega
  refine ⟨x, y, x*y, px, py, by omega, ?_⟩
  unfold Equation
  have inner : 4*x*y = n*(x+y+1) := by
    have h42 : 4*(x+1) = n+7 := by omega
    have h41 : n*(4*(x+1)) = 4*(n*(x+1)) := by grind
    have conn : n*(n+7) = n*(4*(x+1)) := by rw [← h42]
    have key : 4*(3*y) = 4*(n*(x+1)) := by
      have s : 4*(3*y) = 12*y := by grind
      omega
    have h3y : 3*y = n*(x+1) := by omega
    have k1 : 4*x*y = (n+3)*y := by grind
    have k2 : (n+3)*y = n*y + 3*y := by grind
    have k3 : n*y + n*(x+1) = n*(y+x+1) := by grind
    omega
  have h1 : y*(x*y) + x*(x*y) + x*y = (x*y)*(x+y+1) := by grind
  have h2' : 4*x*y*(x*y) = (x*y)*(4*x*y) := by grind
  have h3 : n*((x*y)*(x+y+1)) = (x*y)*(n*(x+y+1)) := by grind
  rw [h2', h1, h3]
  exact congrArg (fun t : Nat => (x*y)*t) inner

/-! ## Family: n is thirteen mod twenty four -/

theorem solv_13mod24 (n : Nat) (h : n % 24 = 13) : Solvable n := by
  have h2 : 2 ≤ n := by omega
  obtain ⟨x, hx⟩ : ∃ x, n + 3 = 4*x := ⟨(n+3)/4, by omega⟩
  have h4x : 4*x = n + 3 := by omega
  have px : 0 < x := by omega
  have pn : 0 < n := by omega
  have pnx : 0 < n*x := Nat.mul_pos pn px
  have hn3 : n % 3 = 1 := by omega
  have hx3 : x % 3 = 1 := by omega
  have hw3 : (n*x) % 3 = 1 := by rw [Nat.mul_mod]; omega
  obtain ⟨y, hy⟩ : ∃ y, n*x + 2 = 3*y := ⟨(n*x+2)/3, by omega⟩
  have h3y : 3*y = n*x + 2 := by omega
  have py : 0 < y := by omega
  have hw2 : (n*x) % 2 = 0 := by rw [Nat.mul_mod]; omega
  have hwy2 : ((n*x)*y) % 2 = 0 := by rw [Nat.mul_mod]; omega
  obtain ⟨z, hz⟩ : ∃ z, (n*x)*y = 2*z := ⟨(n*x)*y/2, by omega⟩
  have h2z : 2*z = (n*x)*y := by omega
  have pz : 0 < z := by
    have : 0 < (n*x)*y := Nat.mul_pos pnx py
    omega
  refine ⟨x, y, z, px, py, pz, ?_⟩
  unfold Equation
  -- the cleared core identity
  have inner : 4*x*((n*x)*y) = n*((n*x)*y + x*(n*x) + 2*x) := by
    have a1 : 4*x*((n*x)*y) = (4*x)*((n*x)*y) := by grind
    have a2 : (4*x)*((n*x)*y) = (n+3)*((n*x)*y) :=
      congrArg (fun t : Nat => t*((n*x)*y)) h4x
    have a3 : (n+3)*((n*x)*y) = n*((n*x)*y) + 3*((n*x)*y) := by grind
    have a4 : n*((n*x)*y + x*(n*x) + 2*x)
        = n*((n*x)*y) + n*(x*(n*x)) + n*(2*x) := by grind
    have a5 : n*(x*(n*x)) = (n*x)*(n*x) := by grind
    have a6 : n*(2*x) = 2*(n*x) := by grind
    have inner2 : 3*((n*x)*y) = (n*x)*(n*x) + 2*(n*x) := by
      have e1 : 3*((n*x)*y) = (3*y)*(n*x) := by grind
      have e2 : (3*y)*(n*x) = ((n*x)+2)*(n*x) :=
        congrArg (fun t : Nat => t*(n*x)) h3y
      have e3 : ((n*x)+2)*(n*x) = (n*x)*(n*x) + 2*(n*x) := by grind
      omega
    omega
  -- lift by the factor two
  have gL2 : 2*(4*x*y*z) = 4*x*y*((n*x)*y) := by
    rw [← h2z]; grind
  have gR2 : 2*(n*(y*z + x*z + x*y))
      = n*(y*((n*x)*y) + x*((n*x)*y) + 2*(x*y)) := by
    rw [← h2z]; grind
  have lifted : 4*x*y*((n*x)*y)
      = n*(y*((n*x)*y) + x*((n*x)*y) + 2*(x*y)) := by
    have Lf : 4*x*y*((n*x)*y) = y*(4*x*((n*x)*y)) := by grind
    have Rf : n*(y*((n*x)*y) + x*((n*x)*y) + 2*(x*y))
        = y*(n*((n*x)*y + x*(n*x) + 2*x)) := by grind
    rw [Lf, Rf]
    exact congrArg (fun t : Nat => y*t) inner
  have both : 2*(4*x*y*z) = 2*(n*(y*z + x*z + x*y)) := by
    grind
  omega

/-! ## Family: d divides n+1 (no primality) -/

theorem solv_shift (n d : Nat) (hn : 2 ≤ n)
    (hd : d ∣ n+1) (h4 : 4 ∣ n+d) : Solvable n := by
  obtain ⟨k, hk⟩ := hd
  obtain ⟨x, hx⟩ := h4
  have h4x : 4*x = n+d := by omega
  have hk' : n+1 = d*k := by omega
  have pn : 0 < n := by omega
  have pd : 0 < d := by omega
  have px : 0 < x := by omega
  have pnx : 0 < n*x := Nat.mul_pos pn px
  obtain ⟨y, hy⟩ : ∃ y, d*y = x*(n+1) := ⟨x*k, by
    rw [hk']; grind⟩
  obtain ⟨z, hz⟩ : ∃ z, d*z = n*x*(n+1) := ⟨n*x*k, by
    rw [hk']; grind⟩
  have py : 0 < y := by
    have h0 : 0 < x*(n+1) := Nat.mul_pos px (by omega)
    by_cases g : y = 0
    · rw [g, Nat.mul_zero] at hy; omega
    omega
  have pz : 0 < z := by
    have h0 : 0 < n*x*(n+1) := Nat.mul_pos pnx (by omega)
    by_cases g : z = 0
    · rw [g, Nat.mul_zero] at hz; omega
    omega
  refine ⟨x, y, z, px, py, pz, ?_⟩
  unfold Equation
  have C : 4*n*x*x*x*(n+1)*(n+1) = n*(4*x*x*x*(n+1)*(n+1)) := by grind
  have ddL : d*d*(4*x*y*z) = 4*x*(d*y)*(d*z) := by grind
  have ddL' : d*d*(4*x*y*z) = n*(4*x*x*x*(n+1)*(n+1)) := by
    rw [ddL, hy, hz]; grind
  have BC : (d*x)*(n*x*(n+1)) + (d*x)*(x*(n+1)) = d*(x*x*(n+1)*(n+1)) := by grind
  have ddR : d*d*(n*(y*z + x*z + x*y)) = n*(4*x*x*x*(n+1)*(n+1)) := by
    have p0 : d*d*(n*(y*z + x*z + x*y)) = n*(d*d*(y*z + x*z + x*y)) := by grind
    have p1 : d*d*(y*z + x*z + x*y)
        = (d*y)*(d*z) + (d*x)*(d*z) + (d*x)*(d*y) := by grind
    have A1 : x*(n+1)*(n*x*(n+1)) = n*(x*x*(n+1)*(n+1)) := by grind
    have sum : n*(x*x*(n+1)*(n+1)) + d*(x*x*(n+1)*(n+1))
        = (n+d)*(x*x*(n+1)*(n+1)) := by grind
    have nd4 : (n+d)*(x*x*(n+1)*(n+1)) = 4*x*(x*x*(n+1)*(n+1)) := by
      rw [← h4x]; grind
    rw [p0, p1, hy, hz, A1, BC, sum, nd4]
    grind
  have inner : 4*x*y*z = n*(y*z + x*z + x*y) := by
    have pdd : 0 < d*d := Nat.mul_pos pd pd
    have H : d*d*(4*x*y*z) = d*d*(n*(y*z + x*z + x*y)) := by
      grind
    exact Nat.eq_of_mul_eq_mul_left pdd H
  exact inner

/-! ## The master identity -/

/-- If n*(x+y+c) = 4*x*y and c*z = x*y then n has a solution with
    denominators x, y, z. This packages the identity
    (4x-n)(4y-n) = n(n+4c) in additive form. -/
theorem master (n x y c z : Nat) (px : 0 < x) (py : 0 < y)
    (hK : n*(x+y+c) = 4*x*y) (hz : c*z = x*y) : Equation n x y z := by
  unfold Equation
  have e1 : 4*x*y*z = (n*(x+y+c))*z := by grind
  have e2 : (n*(x+y+c))*z = n*((x+y+c)*z) := by grind
  have e3 : (x+y+c)*z = x*z + y*z + c*z := by grind
  rw [e1, e2, e3, hz]
  grind

/-! ## The split: any n at least two not one mod twenty four -/

theorem solv_non1mod24 (n : Nat) (h2 : 2 ≤ n) (hq : n % 24 ≠ 1) : Solvable n := by
  by_cases h0 : n % 2 = 0
  · exact solv_even n h2 (by omega)
  by_cases h3 : n % 3 = 0
  · exact solv_3div n h2 (by omega)
  by_cases h4 : n % 4 = 3
  · exact solv_3mod4 n h2 h4
  by_cases h5 : n % 12 = 5
  · exact solv_5mod12 n h5
  by_cases h13 : n % 24 = 13
  · exact solv_13mod24 n h13
  omega

/-! ## The reduction -/

/-- Any counterexample has every divisor at least two congruent to one
    mod twenty four; in particular it is not divisible by two or three. -/
theorem hard_reduce (n q : Nat) (hn : 2 ≤ n) (h : ¬ Solvable n)
    (hq1 : q ∣ n) (hq2 : 2 ≤ q) : q % 24 = 1 := by
  by_cases hq : q % 24 = 1
  · exact hq
  have hs : Solvable q := solv_non1mod24 q hq2 hq
  obtain ⟨k, hk⟩ := hq1
  have pk : 0 < k := by omega
  have pq : 0 < q := by omega
  exact absurd (scale_solvable q k pq pk hs) h

#print axioms scale
#print axioms solv_even
#print axioms solv_3div
#print axioms solv_3mod4
#print axioms solv_5mod12
#print axioms solv_13mod24
#print axioms solv_shift
#print axioms master
#print axioms solv_non1mod24
#print axioms hard_reduce

end Nine.Straus
