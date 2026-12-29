import Proofs.Straus

/- Probe: which core-Lean steps work for the uniform cover of the hard class.
   Every example is independent; a failure here is information, not a defect. -/
namespace Nine.CoverProbe
open Nine.Fractions Nine.Straus

set_option maxHeartbeats 1000000

macro "nr" : tactic =>
  `(tactic| simp [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc, Nat.mul_add,
                 Nat.add_mul, Nat.mul_one, Nat.one_mul, Nat.add_comm,
                 Nat.add_left_comm, Nat.add_assoc])

/-! ## Signature receipts -/
#check @Nat.mod_mod_of_dvd
#check @Nat.mul_mod
#check @Nat.add_mod
#check @Nat.eq_of_mul_eq_mul_left
#check @Nat.dvd_of_mod_eq_zero
#check @List.any_eq_true
#check @List.find?_some
#check @Nat.mul_pos

/-! ## P1: omega propagating residues from a large modulus -/
example (n : Nat) (h : n % 73920 = 1513) : n % 560 = 1513 % 560 := by omega
example (n : Nat) (h : n % 73920 = 1513) : (n + 27) % 28 = 0 := by omega
example (n : Nat) (h : n % 73920 = 1513) : n % 9240 = 1513 := by omega
example (n : Nat) (h : n % 73920 = 1513) : n % 24 = 1 := by omega
example (n : Nat) (h : n % 73920 = 1513) : 2 ≤ n := by omega

/-! ## P1b: the same through Nat.mod_mod_of_dvd -/
example (n : Nat) (h : n % 73920 = 1513) : n % 560 = 1513 % 560 := by
  have hd : 560 ∣ 73920 := by decide
  have e := Nat.mod_mod_of_dvd 73920 hd (n := n)
  rw [h] at e
  exact e

/-! ## P2: divisibility of products of linear factors -/
example (n : Nat) (h : n % 73920 = 1513) : 28 ∣ n * (n + 27) := by
  have z : (n + 27) % 28 = 0 := by omega
  apply Nat.dvd_of_mod_eq_zero
  rw [Nat.mul_mod n (n + 27) 28, z, Nat.mul_zero]
  omega

example (n : Nat) (h : n % 73920 = 1513) : 560 ∣ n * (n + 7) * (n + 27) := by
  have h1 : n % 560 = 1513 % 560 := by omega
  have h2 : (n + 7) % 560 = (1513 + 7) % 560 := by omega
  have h3 : (n + 27) % 560 = (1513 + 27) % 560 := by omega
  apply Nat.dvd_of_mod_eq_zero
  rw [Nat.mul_mod (n * (n + 7)) (n + 27) 560, Nat.mul_mod n (n + 7) 560, h1, h2, h3]
  decide

/-! ## P3: the general master family at a literal residue -/
theorem probe_family (n : Nat) (h : n % 73920 = 1513) : Solvable n := by
  have hn : 2 ≤ n := by omega
  have d1 : 4 ∣ n + 7 := Nat.dvd_of_mod_eq_zero (by omega)
  have d2 : 28 ∣ n * (n + 27) := by
    have z : (n + 27) % 28 = 0 := by omega
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.mul_mod n (n + 27) 28, z, Nat.mul_zero]
    omega
  have d3 : 560 ∣ n * (n + 7) * (n + 27) := by
    have h1 : n % 560 = 1513 % 560 := by omega
    have h2 : (n + 7) % 560 = (1513 + 7) % 560 := by omega
    have h3 : (n + 27) % 560 = (1513 + 27) % 560 := by omega
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.mul_mod (n * (n + 7)) (n + 27) 560, Nat.mul_mod n (n + 7) 560, h1, h2, h3]
    decide
  obtain ⟨x, hx⟩ := d1
  obtain ⟨y, hy⟩ := d2
  obtain ⟨z, hz⟩ := d3
  have px : 0 < x := by
    by_cases g : x = 0
    · rw [g, Nat.mul_zero] at hx; omega
    omega
  have pL : 0 < n * (n + 27) := Nat.mul_pos (by omega) (by omega)
  have py : 0 < y := by
    by_cases g : y = 0
    · rw [g, Nat.mul_zero] at hy; omega
    omega
  have pL3 : 0 < n * (n + 7) * (n + 27) := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  have pz : 0 < z := by
    by_cases g : z = 0
    · rw [g, Nat.mul_zero] at hz; omega
    omega
  -- a*y = n*(x+5)
  have h4 : 4 * (x + 5) = n + 27 := by omega
  have hy' : 4 * (7 * y) = n * (n + 27) := by rw [← Nat.mul_assoc, ← hy]
  have hy'' : 7 * y = n * (x + 5) := by
    apply Nat.eq_of_mul_eq_mul_left (by omega)
    rw [h4]
    exact hy'
  -- 5*z = x*y
  have hxz : (4 * x) * (28 * y) = (n + 7) * (n * (n + 27)) := by rw [hx, hy]
  have expand : (4 * x) * (28 * y) = 112 * (x * y) := by nr
  have expand2 : (n + 7) * (n * (n + 27)) = n * (n + 7) * (n + 27) := by nr
  have hz' : 112 * (5 * z) = n * (n + 7) * (n + 27) := by rw [← Nat.mul_assoc, ← hz]
  have key : 112 * (x * y) = 112 * (5 * z) := by rw [← expand, hxz, expand2, ← hz']
  have hcz : 5 * z = x * y := Nat.eq_of_mul_eq_mul_left (by omega) key
  -- the master identity
  have step1 : 4 * x * y = (n + 7) * y := by rw [← hx]
  have step2 : (n + 7) * y = n * y + 7 * y := Nat.add_mul (n + 7) y
  have step3 : n * y + 7 * y = n * y + n * (x + 5) := by rw [hy'']
  have step4 : n * y + n * (x + 5) = n * (y + (x + 5)) := (Nat.mul_add n y (x + 5)).symm
  have step5 : y + (x + 5) = x + y + 5 := by omega
  have hK : n * (x + y + 5) = 4 * x * y := by
    rw [step1, step2, step3, step4, step5]
  exact ⟨x, y, z, px, py, pz, master n x y 5 z px py hK hcz⟩

/-! ## P4: scaling case for multiples of five -/
example (n m : Nat) (h : n = 5 * m) (h1 : n % 24 = 1) : m % 24 ≠ 1 := by
  intro hc
  omega

/-! ## P5: bounded finite enumeration by kernel decide -/
def validAt (p : Nat × Nat) (r : Nat) : Bool :=
  ((r + p.1) % 4 == 0) &&
  ((r * (r + p.1 + 4 * p.2)) % (4 * p.1) == 0) &&
  ((r * (r + p.1) * (r + p.1 + 4 * p.2)) % (16 * p.1 * p.2) == 0)

example : validAt (7, 5) 1513 = true := by decide

example : ∀ k < 3, ∀ r < 400,
    ((k * 400 + r) % 24 == 1) →
      (List [(3, 5), (3, 11), (7, 1), (7, 2), (7, 4), (7, 5), (7, 10), (7, 20),
             (11, 1), (11, 3), (11, 5), (11, 15)].any
        (fun p => validAt p (k * 400 + r))) = true ∨
      (k * 400 + r) % 5 == 0 ∨
      (List [1, 169, 289, 361, 529, 841, 961].contains (k * 400 + r)) := by decide

#check @List.any_eq_true

end Nine.CoverProbe
