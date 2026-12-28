/- Four over n: residual-class families inside the hard class one mod
   twenty four. The campaign reduction leaves the primes p = 1 mod 24;
   these families solve a positive fraction of them by uniform witnesses
   drawn from the master identity n*(x+y+c) = 4*x*y with c | x*y, in
   product form (4x-n)(4y-n) = n(n+4c):

   - the densest residual family: n thirty seven mod sixty, layer
     c = 5, D = 3, witnesses x = (n+3)/4, y = n(n+23)/12, z = x*y/5;
     it captures every prime p = 1 mod 24 with p = 97 mod 120, one
     fifth of the class;
   - the aligned family: n seventeen mod twenty eight, layer c = 1,
     D = 7, witnesses x = (n+7)/4, y = n(n+11)/28, z = x*y; it
     captures every prime p = 1 mod 24 with p = 73 mod 168, one
     sixth of the target primes;
   - the even-row family: n forty one mod fifty six, layer c = 2,
     D = 7, witnesses x = (n+7)/4, y = n(n+15)/28, z = x*y/2; it
     captures every prime p = 1 mod 24 with p = 97 mod 168, one
     sixth of the target primes.

   Lean core only, in the style of Proofs/Straus.lean. -/
namespace Nine.Residual

set_option maxHeartbeats 1600000

/-- The equation and solvability, local copies in the style of
    Proofs/Fractions.lean. -/
def Equation (n x y z : Nat) := 4*x*y*z = n*(y*z+x*z+x*y)

def Solvable (n : Nat) := ∃ x y z, 0<x ∧ 0<y ∧ 0<z ∧ Equation n x y z

/-- Ring-normalization over Nat with core lemmas only. -/
macro "nr" : tactic =>
  `(tactic| simp [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc, Nat.mul_add,
                 Nat.add_mul, Nat.mul_one, Nat.one_mul, Nat.add_comm,
                 Nat.add_left_comm, Nat.add_assoc])

/-! ## Family: n is thirty seven mod sixty (layer five, D = 3) -/

/-- The densest residual family. For n thirty seven mod sixty the
    master layer c = 5 with D = 4x - n = 3 solves: x = (n+3)/4,
    y = n(n+23)/12 and z = x*y/5 are the denominators, from
    n*(x+y+5) = 4*x*y. Every prime p = 1 mod 24 with p = 97
    mod 120 lies in this class. -/
theorem solv_37mod60 (n : Nat) (h : n % 60 = 37) : Solvable n := by
  have h2 : 2 ≤ n := by omega
  obtain ⟨j, hj⟩ : ∃ j, n + 3 = 20*j := ⟨(n+3)/20, by omega⟩
  have h12 : (n*(n+23)) % 12 = 0 := by
    have z : (n+23) % 12 = 0 := by omega
    rw [Nat.mul_mod n (n+23) 12, z, Nat.mul_zero]
    try omega
  obtain ⟨y, hy⟩ : ∃ y, n*(n+23) = 12*y := ⟨n*(n+23)/12, by omega⟩
  have h4x : 4*(5*j) = n + 3 := by omega
  have h12y : 12*y = n*(n+23) := by omega
  have px : 0 < 5*j := by omega
  have py : 0 < y := by
    have h0 : 0 < n*(n+23) := Nat.mul_pos (by omega) (by omega)
    omega
  refine ⟨5*j, y, j*y, px, py, Nat.mul_pos (show 0 < j by omega) py, ?_⟩
  unfold Equation
  have inner : 4*(5*j)*y = n*((5*j)+y+5) := by
    have h45 : 4*((5*j)+5) = n+23 := by omega
    have q2 : n*(4*((5*j)+5)) = n*(n+23) :=
      congrArg (fun t : Nat => n*t) h45
    have q1 : n*(4*((5*j)+5)) = 4*(n*((5*j)+5)) := by nr
    have h3y : 3*y = n*((5*j)+5) := by omega
    have k1 : 4*(5*j)*y = (n+3)*y := by
      have c := congrArg (fun t : Nat => t*y) h4x
      exact c
    have k2 : (n+3)*y = n*y + 3*y := by nr
    have k3 : n*y + n*((5*j)+5) = n*(y+(5*j)+5) := by nr
    rw [k1, k2, h3y, k3]; nr
  have h1 : y*(j*y) + (5*j)*(j*y) + (5*j)*y = (j*y)*((5*j)+y+5) := by nr
  have h2' : 4*(5*j)*y*(j*y) = (j*y)*(4*(5*j)*y) := by nr
  have h3 : n*((j*y)*((5*j)+y+5)) = (j*y)*(n*((5*j)+y+5)) := by nr
  rw [h2', h1, h3]
  exact congrArg (fun t : Nat => (j*y)*t) inner

/-! ## Family: n is seventeen mod twenty eight (layer one, D = 7) -/

/-- The aligned family. For n seventeen mod twenty eight the master
    layer c = 1 with D = 4x - n = 7 solves: x = (n+7)/4, y = n(n+11)/28
    and z = x*y are the denominators, from n*(x+y+1) = 4*x*y. Every
    prime p = 1 mod 24 with p = 73 mod 168 lies in this class. -/
theorem solv_17mod28 (n : Nat) (h : n % 28 = 17) : Solvable n := by
  have h2 : 2 ≤ n := by omega
  obtain ⟨x, hx⟩ : ∃ x, n + 7 = 4*x := ⟨(n+7)/4, by omega⟩
  have h28 : (n*(n+11)) % 28 = 0 := by
    have z : (n+11) % 28 = 0 := by omega
    rw [Nat.mul_mod n (n+11) 28, z, Nat.mul_zero]
    try omega
  obtain ⟨y, hy⟩ : ∃ y, n*(n+11) = 28*y := ⟨n*(n+11)/28, by omega⟩
  have h4x : 4*x = n + 7 := by omega
  have h28y : 28*y = n*(n+11) := by omega
  have px : 0 < x := by omega
  have py : 0 < y := by
    have h0 : 0 < n*(n+11) := Nat.mul_pos (by omega) (by omega)
    omega
  refine ⟨x, y, x*y, px, py, Nat.mul_pos px py, ?_⟩
  unfold Equation
  have inner : 4*x*y = n*(x+y+1) := by
    have h42 : 4*(x+1) = n+11 := by omega
    have q2 : n*(4*(x+1)) = n*(n+11) :=
      congrArg (fun t : Nat => n*t) h42
    have q1 : n*(4*(x+1)) = 4*(n*(x+1)) := by nr
    have h7y : 7*y = n*(x+1) := by omega
    have k1 : 4*x*y = (n+7)*y := by
      have c := congrArg (fun t : Nat => t*y) h4x
      exact c
    have k2 : (n+7)*y = n*y + 7*y := by nr
    have k3 : n*y + n*(x+1) = n*(y+x+1) := by nr
    rw [k1, k2, h7y, k3]; nr
  have h1 : y*(x*y) + x*(x*y) + x*y = (x*y)*(x+y+1) := by nr
  have h2' : 4*x*y*(x*y) = (x*y)*(4*x*y) := by nr
  have h3 : n*((x*y)*(x+y+1)) = (x*y)*(n*(x+y+1)) := by nr
  rw [h2', h1, h3]
  exact congrArg (fun t : Nat => (x*y)*t) inner

/-! ## Family: n is forty one mod fifty six (layer two, D = 7) -/

/-- The even-row family. For n forty one mod fifty six the master
    layer c = 2 with D = 4x - n = 7 solves: x = (n+7)/4, y = n(n+15)/28
    and z = x*y/2 are the denominators, from n*(x+y+2) = 4*x*y. Every
    prime p = 1 mod 24 with p = 97 mod 168 lies in this class. -/
theorem solv_41mod56 (n : Nat) (h : n % 56 = 41) : Solvable n := by
  have h2 : 2 ≤ n := by omega
  obtain ⟨i, hi⟩ : ∃ i, n + 7 = 8*i := ⟨(n+7)/8, by omega⟩
  have h28 : (n*(n+15)) % 28 = 0 := by
    have z : (n+15) % 28 = 0 := by omega
    rw [Nat.mul_mod n (n+15) 28, z, Nat.mul_zero]
    try omega
  obtain ⟨y, hy⟩ : ∃ y, n*(n+15) = 28*y := ⟨n*(n+15)/28, by omega⟩
  have h8i : 8*i = n + 7 := by omega
  have px : 0 < 2*i := by omega
  have py : 0 < y := by
    have h0 : 0 < n*(n+15) := Nat.mul_pos (by omega) (by omega)
    omega
  refine ⟨2*i, y, i*y, px, py, Nat.mul_pos (show 0 < i by omega) py, ?_⟩
  unfold Equation
  have inner : 4*(2*i)*y = n*((2*i)+y+2) := by
    have h82 : 8*(i+1) = n+15 := by omega
    have q2 : n*(8*(i+1)) = n*(n+15) :=
      congrArg (fun t : Nat => n*t) h82
    have q1 : n*(8*(i+1)) = 8*(n*(i+1)) := by nr
    have h7y : 7*y = 2*(n*(i+1)) := by omega
    have k1 : 4*(2*i)*y = (n+7)*y := by
      have c := congrArg (fun t : Nat => t*y) (show 4*(2*i) = n+7 by omega)
      exact c
    have k2 : (n+7)*y = n*y + 7*y := by nr
    have k3 : n*y + 2*(n*(i+1)) = n*(y+(2*i)+2) := by nr
    rw [k1, k2, h7y, k3]; nr
  have h1 : y*(i*y) + (2*i)*(i*y) + (2*i)*y = (i*y)*((2*i)+y+2) := by nr
  have h2' : 4*(2*i)*y*(i*y) = (i*y)*(4*(2*i)*y) := by nr
  have h3 : n*((i*y)*((2*i)+y+2)) = (i*y)*(n*((2*i)+y+2)) := by nr
  rw [h2', h1, h3]
  exact congrArg (fun t : Nat => (i*y)*t) inner

#print axioms solv_37mod60
#print axioms solv_17mod28
#print axioms solv_41mod56

end Nine.Residual
