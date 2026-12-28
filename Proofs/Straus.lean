import Proofs.Fractions

/- Four over n: uniform families and the reduction to primes one mod twenty
   four. Every statement here is unconditional. New laws:

   - divisor scaling of witnesses (any solution lifts along multiples),
   - the splitting family for n one less than a multiple of four,
   - the divisor-shift family for n five mod twelve,
   - the even-numerator family for n thirteen mod twenty four,
   - the d divides n+1 family (no primality needed),
   - the master identity: from n*(x+y+c) = 4*x*y and c | x*y a solution,
   - the reduction: a counterexample has every divisor one mod twenty four,
   - the least counterexample: one mod twenty four and no factorization
     into two factors at least two, hence a prime p one mod twenty four,
   - no self-covering row: no divisor of h*h is minus h modulo 4*h - 1.

   Lean core only, in the style of Proofs/Fractions.lean. -/
namespace Nine.Straus
open Nine.Fractions

set_option maxHeartbeats 1600000

/-- Ring-normalization over Nat with core lemmas only. -/
macro "nr" : tactic =>
  `(tactic| simp [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc, Nat.mul_add,
                 Nat.add_mul, Nat.mul_one, Nat.one_mul, Nat.add_comm,
                 Nat.add_left_comm, Nat.add_assoc])

/-! ## Divisor scaling -/

theorem scale (m k a b c : Nat) (h : Equation m a b c) :
    Equation (m*k) (a*k) (b*k) (c*k) := by
  unfold Equation at h ⊢
  have eL : 4*(a*k)*(b*k)*(c*k) = (4*a*b*c)*(k*k*k) := by nr
  have eR : (m*k)*((b*k)*(c*k)+(a*k)*(c*k)+(a*k)*(b*k))
      = m*(b*c+a*c+a*b)*(k*k*k) := by nr
  rw [eL, eR]
  exact congrArg (fun t : Nat => t*(k*k*k)) h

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
  have e1 : 4*k*(2*k)*(2*k) = 16*(k*k*k) := by nr
  have d1 : (2*k)*((2*k)*(2*k) + k*(2*k) + k*(2*k))
      = (2*k)*((2*k)*(2*k)) + (2*k)*(k*(2*k)) + (2*k)*(k*(2*k)) := by nr
  have d2 : (2*k)*((2*k)*(2*k)) = 8*(k*k*k) := by nr
  have d3 : (2*k)*(k*(2*k)) = 4*(k*k*k) := by nr
  rw [e1, d1, d2, d3]
  omega

/-! ## Family: three divides n -/

theorem solv_3div (n : Nat) (h2 : 2 ≤ n) (d : 3 ∣ n) : Solvable n := by
  obtain ⟨k, rfl⟩ := d
  have pk : 0 < k := by omega
  refine ⟨k, 2*(3*k), 2*(3*k), pk, by omega, by omega, ?_⟩
  unfold Equation
  have e1 : 4*k*(2*(3*k))*(2*(3*k)) = 144*(k*k*k) := by nr
  have d1 : (3*k)*((2*(3*k))*(2*(3*k)) + k*(2*(3*k)) + k*(2*(3*k)))
      = (3*k)*((2*(3*k))*(2*(3*k))) + (3*k)*(k*(2*(3*k))) + (3*k)*(k*(2*(3*k))) := by nr
  have d2 : (3*k)*((2*(3*k))*(2*(3*k))) = 108*(k*k*k) := by nr
  have d3 : (3*k)*(k*(2*(3*k))) = 18*(k*k*k) := by nr
  rw [e1, d1, d2, d3]
  omega

/-! ## Family: n is three mod four (splitting law) -/

theorem solv_3mod4 (n : Nat) (h2 : 2 ≤ n) (h : n % 4 = 3) : Solvable n := by
  obtain ⟨x, hx⟩ : ∃ x, n + 1 = 4*x := ⟨(n+1)/4, by omega⟩
  have h4x : 4*x = n + 1 := by omega
  have px : 0 < x := by omega
  have pn : 0 < n := by omega
  have pnx : 0 < n*x := Nat.mul_pos pn px
  refine ⟨x, n*x+1, (n*x)*(n*x+1), px, by omega,
    Nat.mul_pos pnx (by omega), ?_⟩
  unfold Equation
  have inner : (n*x)*(n*x+1)*(4*x) = n*((n*x+x)*(n*x+1)) := by
    have LA : (n*x)*(n*x+1)*(4*x) = (n*x+1)*((n*x)*(4*x)) := by nr
    have RB : n*((n*x+x)*(n*x+1)) = (n*x+1)*(n*(n*x+x)) := by nr
    rw [LA, RB]
    have inner2 : (n*x)*(4*x) = n*(n*x+x) := by
      have L4 : (n*x)*(4*x) = (4*x)*(n*x) := by nr
      have R4 : n*(n*x+x) = (n+1)*(n*x) := by nr
      rw [L4, R4]
      exact congrArg (fun t : Nat => t*(n*x)) h4x
    exact congrArg (fun t : Nat => (n*x+1)*t) inner2
  have eL : 4*x*(n*x+1)*((n*x)*(n*x+1))
      = (n*x+1)*((n*x)*(n*x+1)*(4*x)) := by nr
  have eR : n*((n*x+1)*((n*x)*(n*x+1)) + x*((n*x)*(n*x+1)) + x*(n*x+1))
      = (n*x+1)*(n*((n*x+x)*(n*x+1))) := by
    have r1 : (n*x+1)*((n*x)*(n*x+1)) + x*((n*x)*(n*x+1)) + x*(n*x+1)
        = (n*x+1)*((n*x)*(n*x+1) + x*(n*x) + x) := by nr
    have r2 : (n*x)*(n*x+1) + x*(n*x) + x = (n*x+x)*(n*x+1) := by nr
    nr
  rw [eL, eR]
  exact congrArg (fun t : Nat => (n*x+1)*t) inner

/-! ## Family: n is five mod twelve -/

theorem solv_5mod12 (n : Nat) (h : n % 12 = 5) : Solvable n := by
  have h2 : 2 ≤ n := by omega
  obtain ⟨x, hx⟩ : ∃ x, n + 3 = 4*x := ⟨(n+3)/4, by omega⟩
  have h12 : (n*(n+7)) % 12 = 0 := by
    have z : (n+7) % 12 = 0 := by omega
    rw [Nat.mul_mod n (n+7) 12, z, Nat.mul_zero]
    try omega
  obtain ⟨y, hy⟩ : ∃ y, n*(n+7) = 12*y := ⟨n*(n+7)/12, by omega⟩
  have h4x : 4*x = n + 3 := by omega
  have h12y : 12*y = n*(n+7) := by omega
  have px : 0 < x := by omega
  have py : 0 < y := by
    have h0 : 0 < n*(n+7) := Nat.mul_pos (by omega) (by omega)
    omega
  refine ⟨x, y, x*y, px, py, Nat.mul_pos px py, ?_⟩
  unfold Equation
  have inner : 4*x*y = n*(x+y+1) := by
    have h42 : 4*(x+1) = n+7 := by omega
    have q2 : n*(4*(x+1)) = n*(n+7) := congrArg (fun t : Nat => n*t) h42
    have q1 : n*(4*(x+1)) = 4*(n*(x+1)) := by nr
    have h3y : 3*y = n*(x+1) := by omega
    have k1 : 4*x*y = (n+3)*y := by
      have c := congrArg (fun t : Nat => t*y) h4x
      have d : (4*x)*y = 4*x*y := by nr
      omega
    have k2 : (n+3)*y = n*y + 3*y := by nr
    have k3 : n*y + n*(x+1) = n*(y+x+1) := by nr
    rw [k1, k2, h3y, k3]; nr
  have h1 : y*(x*y) + x*(x*y) + x*y = (x*y)*(x+y+1) := by nr
  have h2' : 4*x*y*(x*y) = (x*y)*(4*x*y) := by nr
  have h3 : n*((x*y)*(x+y+1)) = (x*y)*(n*(x+y+1)) := by nr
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
  have hw3 : (n*x) % 3 = 1 := by
    rw [Nat.mul_mod n x 3, hn3, hx3]
    try omega
  have hny3 : (n*x+2) % 3 = 0 := by omega
  obtain ⟨y, hy⟩ : ∃ y, n*x + 2 = 3*y := ⟨(n*x+2)/3, by omega⟩
  have h3y : 3*y = n*x + 2 := by omega
  have py : 0 < y := by omega
  have hw2 : (n*x) % 2 = 0 := by
    have n2 : n % 2 = 1 := by omega
    have x2 : x % 2 = 0 := by omega
    rw [Nat.mul_mod n x 2, n2, x2]
    try omega
  have hwy2 : ((n*x)*y) % 2 = 0 := by
    rw [Nat.mul_mod (n*x) y 2, hw2, Nat.zero_mul]
    try omega
  obtain ⟨z, hz⟩ : ∃ z, (n*x)*y = 2*z := ⟨(n*x)*y/2, by omega⟩
  have h2z : 2*z = (n*x)*y := by omega
  have pz : 0 < z := by
    have h0 : 0 < (n*x)*y := Nat.mul_pos pnx py
    omega
  refine ⟨x, y, z, px, py, pz, ?_⟩
  unfold Equation
  have inner : 4*x*((n*x)*y) = n*((n*x)*y + x*(n*x) + 2*x) := by
    have a2 : (4*x)*((n*x)*y) = (n+3)*((n*x)*y) :=
      congrArg (fun t : Nat => t*((n*x)*y)) h4x
    have a1 : 4*x*((n*x)*y) = (4*x)*((n*x)*y) := by nr
    have a3 : (n+3)*((n*x)*y) = n*((n*x)*y) + 3*((n*x)*y) := by nr
    have a4 : n*((n*x)*y + x*(n*x) + 2*x)
        = n*((n*x)*y) + n*(x*(n*x)) + n*(2*x) := by nr
    have a5 : n*(x*(n*x)) = (n*x)*(n*x) := by nr
    have a6 : n*(2*x) = 2*(n*x) := by nr
    have inner2 : 3*((n*x)*y) = (n*x)*(n*x) + 2*(n*x) := by
      have e1 : 3*((n*x)*y) = (3*y)*(n*x) := by nr
      have e2 : (3*y)*(n*x) = ((n*x)+2)*(n*x) :=
        congrArg (fun t : Nat => t*(n*x)) h3y
      have e3 : ((n*x)+2)*(n*x) = (n*x)*(n*x) + 2*(n*x) := by nr
      omega
    omega
  have gL2 : 2*(4*x*y*z) = 4*x*y*((n*x)*y) := by
    rw [show (n*x)*y = 2*z from h2z.symm]
    nr
  have gR2 : 2*(n*(y*z + x*z + x*y))
      = n*(y*((n*x)*y) + x*((n*x)*y) + 2*(x*y)) := by
    rw [show (n*x)*y = 2*z from h2z.symm]
    nr
  have lifted : 4*x*y*((n*x)*y)
      = n*(y*((n*x)*y) + x*((n*x)*y) + 2*(x*y)) := by
    have Lf : 4*x*y*((n*x)*y) = y*(4*x*((n*x)*y)) := by nr
    have Rf : n*(y*((n*x)*y) + x*((n*x)*y) + 2*(x*y))
        = y*(n*((n*x)*y + x*(n*x) + 2*x)) := by nr
    rw [Lf, Rf]
    exact congrArg (fun t : Nat => y*t) inner
  have both : 2*(4*x*y*z) = 2*(n*(y*z + x*z + x*y)) := by
    rw [gL2, gR2]
    exact lifted
  omega

/-! ## Family: d divides n+1 (no primality) -/

theorem solv_shift (n d : Nat) (hn : 2 ≤ n)
    (hd : d ∣ n+1) (h4 : 4 ∣ n+d) : Solvable n := by
  obtain ⟨k, hk⟩ := hd
  obtain ⟨x, hx⟩ := h4
  have h4x : 4*x = n+d := by omega
  have hk' : n+1 = d*k := by omega
  have pn : 0 < n := by omega
  have pd : 0 < d := by
    by_cases g : d = 0
    · rw [g, Nat.zero_mul] at hk'; omega
    omega
  have px : 0 < x := by omega
  have pnx : 0 < n*x := Nat.mul_pos pn px
  obtain ⟨y, hy⟩ : ∃ y, d*y = x*(n+1) := ⟨x*k, by
    rw [hk']; try nr⟩
  obtain ⟨z, hz⟩ : ∃ z, d*z = n*x*(n+1) := ⟨n*x*k, by
    rw [hk']; try nr⟩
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
  have ddL : d*d*(4*x*y*z) = 4*x*(d*y)*(d*z) := by nr
  have ddL' : d*d*(4*x*y*z) = n*(4*x*x*x*(n+1)*(n+1)) := by
    rw [ddL, hy, hz]; try nr
  have BC : (d*x)*(n*x*(n+1)) + (d*x)*(x*(n+1)) = d*(x*x*(n+1)*(n+1)) := by
    have f3 : n*x+x = x*(n+1) := by nr
    have f1 : (n*x+x)*(n+1) = (n*x)*(n+1) + x*(n+1) := by nr
    have f2 : (d*x)*((n*x+x)*(n+1)) = (d*x)*((n*x)*(n+1)) + (d*x)*(x*(n+1)) := by
      rw [f1, Nat.mul_add]
    have f4 : (d*x)*((n*x)*(n+1)) + (d*x)*(x*(n+1)) = (d*x)*((n*x+x)*(n+1)) := f2.symm
    rw [f4, f3]; nr
  have ddR : d*d*(n*(y*z + x*z + x*y)) = n*(4*x*x*x*(n+1)*(n+1)) := by
    have p0 : d*d*(n*(y*z + x*z + x*y)) = n*(d*d*(y*z + x*z + x*y)) := by nr
    have p1 : d*d*(y*z + x*z + x*y)
        = (d*y)*(d*z) + (d*x)*(d*z) + (d*x)*(d*y) := by nr
    have A1 : x*(n+1)*(n*x*(n+1)) = n*(x*x*(n+1)*(n+1)) := by nr
    have sum : n*(x*x*(n+1)*(n+1)) + d*(x*x*(n+1)*(n+1))
        = (n+d)*(x*x*(n+1)*(n+1)) := by nr
    have nd4 : (n+d)*(x*x*(n+1)*(n+1)) = 4*x*(x*x*(n+1)*(n+1)) := by
      rw [show n+d = 4*x from h4x.symm]
      try nr
    have eN : n*((x*(n+1))*(n*x*(n+1)) + (d*x)*(n*x*(n+1)) + (d*x)*(x*(n+1)))
        = n*((x*(n+1))*(n*x*(n+1))) + n*((d*x)*(n*x*(n+1))) + n*((d*x)*(x*(n+1))) := by nr
    have c1 : n*((x*(n+1))*(n*x*(n+1))) = n*(n*(x*x*(n+1)*(n+1))) :=
      congrArg (fun t : Nat => n*t) A1
    have c2 : n*((d*x)*(n*x*(n+1)) + (d*x)*(x*(n+1)))
        = n*(d*(x*x*(n+1)*(n+1))) := congrArg (fun t : Nat => n*t) BC
    have c3 : n*(n*(x*x*(n+1)*(n+1))) + n*(d*(x*x*(n+1)*(n+1)))
        = n*((n+d)*(x*x*(n+1)*(n+1))) := by
      have s' := congrArg (fun t : Nat => n*t) sum
      have dist : n*(n*(x*x*(n+1)*(n+1)) + d*(x*x*(n+1)*(n+1)))
          = n*(n*(x*x*(n+1)*(n+1))) + n*(d*(x*x*(n+1)*(n+1))) := by nr
      omega
    have c4 : n*((n+d)*(x*x*(n+1)*(n+1))) = n*(4*x*(x*x*(n+1)*(n+1))) :=
      congrArg (fun t : Nat => n*t) nd4
    have c5 : n*(4*x*(x*x*(n+1)*(n+1))) = n*(4*x*x*x*(n+1)*(n+1)) := by nr
    have c6 : n*((d*x)*(n*x*(n+1))) + n*((d*x)*(x*(n+1)))
        = n*((d*x)*(n*x*(n+1)) + (d*x)*(x*(n+1))) := by nr
    rw [p0, p1, hy, hz]
    omega
  have inner : 4*x*y*z = n*(y*z + x*z + x*y) := by
    have pdd : 0 < d*d := Nat.mul_pos pd pd
    have H : d*d*(4*x*y*z) = d*d*(n*(y*z + x*z + x*y)) := by
      rw [ddL', ddR]
    exact Nat.eq_of_mul_eq_mul_left pdd H
  exact inner

/-! ## The master identity -/

/-- If n*(x+y+c) = 4*x*y and c*z = x*y then n has a solution with
    denominators x, y, z. This packages the identity
    (4x-n)(4y-n) = n(n+4c) in additive form. -/
theorem master (n x y c z : Nat) (px : 0 < x) (py : 0 < y)
    (hK : n*(x+y+c) = 4*x*y) (hz : c*z = x*y) : Equation n x y z := by
  unfold Equation
  have e1 : 4*x*y*z = (n*(x+y+c))*z := by rw [← hK]
  have e2 : (n*(x+y+c))*z = n*((x+y+c)*z) := by nr
  have e3 : (x+y+c)*z = x*z + y*z + c*z := by nr
  rw [e1, e2, e3, hz]
  nr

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
  have pk : 0 < k := by
    by_cases g : k = 0
    · rw [g, Nat.mul_zero] at hk; omega
    omega
  have pq : 0 < q := by omega
  have hscaled : Solvable n := by
    rw [hk]; exact scale_solvable q k pq pk hs
  exact absurd hscaled h

/-! ## The least counterexample is prime -/

/-- A least counterexample is one mod twenty four and admits no
    factorization into two factors at least two: a least counterexample
    is a prime p one mod twenty four. -/
theorem least_reduce (n : Nat) (hn : 2 ≤ n) (h : ¬ Solvable n)
    (hmin : ∀ m, 2 ≤ m → m < n → Solvable m) :
    n % 24 = 1 ∧ ∀ a b, 2 ≤ a → 2 ≤ b → a * b ≠ n := by
  have hres : n % 24 = 1 :=
    hard_reduce n n hn h ⟨1, (Nat.mul_one n).symm⟩ hn
  refine ⟨hres, ?_⟩
  intro a b ha hb hab
  have h2b : 2*b ≤ a*b := Nat.mul_le_mul_right b ha
  rw [hab] at h2b
  have hbn : b < n := by omega
  have hs : Solvable b := hmin b hb hbn
  have hba : b*a = n := by rw [Nat.mul_comm b a]; exact hab
  have hscaled : Solvable n := by
    rw [← hba]
    exact scale_solvable b a (by omega) (by omega) hs
  exact h hscaled

/-! ## No self-covering row -/

/-- No divisor e of h*h is minus h modulo 4*h - 1. Writing h*h = e*f,
    both e and f would be at least 3*h - 1, so e*f would exceed h*h.
    In an aligned layer 4*x - p = 4*h - 1 this forbids every row
    divisor drawn from the forced square h*h alone. -/
theorem no_self_covering (h e : Nat) (hp : 1 ≤ h)
    (hd : e ∣ h*h) (hc : (4*h - 1) ∣ e + h) : False := by
  obtain ⟨f, hf⟩ := hd
  have phh : 0 < h*h := Nat.mul_pos (by omega) (by omega)
  have pe : 0 < e := by
    by_cases g : e = 0
    · rw [g, Nat.zero_mul] at hf; omega
    omega
  -- e + h is a positive multiple of 4*h - 1, so e is at least 3*h - 1
  obtain ⟨j, hj⟩ := hc
  have pj : 1 ≤ j := by
    by_cases g : j = 0
    · rw [g, Nat.mul_zero] at hj; omega
    omega
  have hJ : 4*h - 1 ≤ (4*h - 1) * j := by
    obtain ⟨t, ht⟩ : ∃ t, j = t + 1 := ⟨j - 1, by omega⟩
    rw [ht]
    have e1 : (4*h - 1)*(t + 1) = (4*h - 1)*t + (4*h - 1) := by
      rw [Nat.mul_add, Nat.mul_one]
    omega
  have he1 : h + 1 ≤ e := by omega
  -- the complementary factor f satisfies the same congruence, because
  -- 4*h is one above 4*h - 1 and 4*(h*(h+f)) collapses via h*(h+f)
  have key : h * (h + f) = (4*h - 1) * (j * f) := by
    have u1 : h * (h + f) = h*h + h*f := by nr
    have u2 : h*h = e * f := hf
    have u3 : e*f + h*f = (e + h) * f := by nr
    have u4 : (e + h) * f = ((4*h - 1) * j) * f := by rw [hj]
    have u5 : ((4*h - 1)*j)*f = (4*h - 1)*(j*f) := by nr
    omega
  have chain : (4*h - 1)*(h + f) + (h + f) = (4*h - 1) * (4*(j*f)) := by
    have c1 : (4*h - 1)*(h + f) + (h + f) = (4*h)*(h + f) := by
      have s1 : (4*h - 1)*(h + f) + (h + f) = ((4*h - 1) + 1)*(h + f) := by nr
      have s2 : (4*h - 1) + 1 = 4*h := by omega
      rw [s1, s2]
    have c2 : (4*h)*(h + f) = 4*(h*(h + f)) := by nr
    have c3 : 4*(h*(h + f)) = 4*((4*h - 1)*(j*f)) :=
      congrArg (fun t : Nat => 4*t) key
    have c4 : 4*((4*h - 1)*(j*f)) = (4*h - 1)*(4*(j*f)) := by nr
    omega
  -- h + f stays below the multiple, by an additive size comparison
  have hKX : h + f ≤ 4*(j*f) := by
    by_cases g : h + f ≤ 4*(j*f)
    · exact g
    have hK : (4*(j*f)) + 1 ≤ h + f := by omega
    have e1 : (4*h - 1)*((4*(j*f)) + 1)
        = (4*h - 1)*(4*(j*f)) + (4*h - 1) := by
      rw [Nat.mul_add, Nat.mul_one]
    have e2 : (4*h - 1)*((4*(j*f)) + 1) ≤ (4*h - 1)*(h + f) :=
      Nat.mul_le_mul_left (4*h - 1) hK
    omega
  obtain ⟨w, hw⟩ : ∃ w, h + f = (4*h - 1) * w :=
    ⟨4*(j*f) - (h + f), by
      have r2 : (4*h - 1)*(4*(j*f))
          = (4*h - 1)*(4*(j*f) - (h+f)) + (4*h - 1)*(h + f) := by
        have r := Nat.mul_add (4*h - 1) (4*(j*f) - (h+f)) (h+f)
        rw [Nat.sub_add_cancel hKX] at r
        exact r
      omega⟩
  have hW : 4*h - 1 ≤ (4*h - 1) * w := by
    by_cases g : w = 0
    · rw [g, Nat.mul_zero] at hw; omega
    obtain ⟨t, ht⟩ : ∃ t, w = t + 1 := ⟨w - 1, by omega⟩
    rw [ht]
    have e1 : (4*h - 1)*(t + 1) = (4*h - 1)*t + (4*h - 1) := by
      rw [Nat.mul_add, Nat.mul_one]
    omega
  have hf1 : h + 1 ≤ f := by omega
  -- now both factors are above h, contradicting h*h = e*f
  have b1 : (h+1)*(h+1) ≤ e*(h+1) := Nat.mul_le_mul_right (h+1) he1
  have b2 : e*(h+1) ≤ e*f := Nat.mul_le_mul_left e hf1
  have expand : (h+1)*(h+1) = h*h + (h + h) + 1 := by nr
  omega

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
#print axioms least_reduce
#print axioms no_self_covering

end Nine.Straus
