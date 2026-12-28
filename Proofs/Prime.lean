import Init

/- Prime divisors and the empty prime layer for four over n.
   Lean core only, in the style of Proofs/Fractions.lean. New laws:

   - division with remainder, built from scratch by descent,
   - a prime divisor of a product divides one of the factors,
   - every divisor of a product of two primes is one, one of the
     primes, or the product,
   - the empty prime layer: if p is a prime one mod four and p + 4*c
     is prime, then no x and y satisfy p*(x+y+c) = 4*x*y,
   - the campaign form: a prime one mod twenty four has no prime layer,
     every master layer c has p + 4*c composite.

   Consequence: for a prime one mod twenty four the master identity
   lives entirely in composite layers. -/
namespace Nine.Prime
set_option maxHeartbeats 900000

/-- Ring-normalization over Nat with core lemmas only. -/
macro "nr" : tactic =>
  `(tactic| simp [Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc, Nat.mul_add,
                 Nat.add_mul, Nat.mul_one, Nat.one_mul, Nat.add_comm,
                 Nat.add_left_comm, Nat.add_assoc])

/-- A prime is at least two with no divisor strictly between one and
    itself. -/
def Prime1 (p : Nat) : Prop := 2 ≤ p ∧ ∀ m, m ∣ p → m = 1 ∨ m = p

theorem dvd_le (m n : Nat) (hn : 0 < n) (h : m ∣ n) : m ≤ n := by
  obtain ⟨k, hk⟩ := h
  by_cases g : k = 0
  · rw [g, Nat.mul_zero] at hk; omega
  · have h1 := Nat.mul_le_mul_left m (show 1 ≤ k by omega)
    omega

/-- Division with remainder, from scratch by descent. -/
theorem divmod_exist (a b : Nat) (hb : 1 ≤ b) :
    ∃ q r, a = b*q + r ∧ r < b := by
  induction a using Nat.strongRecOn with
  | ind a ih =>
    by_cases h : b ≤ a
    · obtain ⟨q, r, he, hr⟩ := ih (a - b) (by omega)
      refine ⟨q+1, r, ?_, hr⟩
      rw [Nat.mul_add, Nat.mul_one]
      omega
    · refine ⟨0, a, by rw [Nat.mul_zero, Nat.zero_add], by omega⟩

/-- A prime divisor of a product divides one of the factors. -/
theorem prime_dvd_mul (p : Nat) (hp : Prime1 p) :
    ∀ a b, p ∣ a*b → p ∣ a ∨ p ∣ b := by
  have h2 : 2 ≤ p := hp.1
  have pp : 0 < p := by omega
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro b h
    by_cases hd : p ∣ a
    · exact Or.inl hd
    have ha : 1 ≤ a := by
      by_cases g : a = 0
      · rw [g, Nat.zero_mul] at h
        rw [g] at hd
        exact absurd h hd
      · omega
    by_cases hge : p ≤ a
    · obtain ⟨t, r, he, hrp⟩ := divmod_exist a p (by omega)
      have hr1 : 1 ≤ r := by
        by_cases g : r = 0
        · exact absurd (⟨t, by omega⟩ : p ∣ a) hd
        · omega
      have hrb : p ∣ r*b := by
        obtain ⟨k, hk⟩ := h
        have e1 : a*b = p*(t*b) + r*b := by rw [he]; nr
        have htb : p*(t*b) ≤ p*k := by omega
        have hcancel : t*b ≤ k :=
          Nat.le_of_mul_le_mul_right (by rw [Nat.mul_comm (t*b) p, Nat.mul_comm k p]; exact htb) pp
        refine ⟨k - t*b, ?_⟩
        have sub_eq : p*(k - t*b) + p*(t*b) = p*k := by
          have rr := Nat.mul_add p (k - t*b) (t*b)
          rw [Nat.sub_add_cancel hcancel] at rr
          exact rr.symm
        omega
      rcases ih r (by omega) b hrb with hrr | hrb2
      · exact absurd (dvd_le p r hr1 hrr) (by omega)
      · exact Or.inr hrb2
    · obtain ⟨u, w, he2, hwa⟩ := divmod_exist p a ha
      have hwb : p ∣ w*b := by
        obtain ⟨k, hk⟩ := h
        have e1 : p*b = (a*b)*u + w*b := by rw [he2]; nr
        have hku : (a*b)*u = p*(k*u) := by rw [hk]; nr
        have hkub : p*(k*u) ≤ p*b := by omega
        have hcancel : k*u ≤ b :=
          Nat.le_of_mul_le_mul_right (by rw [Nat.mul_comm (k*u) p, Nat.mul_comm b p]; exact hkub) pp
        refine ⟨b - k*u, ?_⟩
        have sub_eq : p*(b - k*u) + p*(k*u) = p*b := by
          have rr := Nat.mul_add p (b - k*u) (k*u)
          rw [Nat.sub_add_cancel hcancel] at rr
          exact rr.symm
        omega
      rcases ih w hwa b hwb with hww | hwb2
      · by_cases g : w = 0
        · rcases hp.2 a ⟨u, by omega⟩ with g2 | g2
          · rw [g2, Nat.one_mul] at h
            exact Or.inr h
          · omega
        · exact absurd (dvd_le p w (by omega) hww) (by omega)
      · exact Or.inr hwb2

/-- Every divisor of a product of two primes. -/
theorem div_prime_pair (p q d s : Nat) (hp : Prime1 p) (hq : Prime1 q)
    (h : d*s = p*q) : d = 1 ∨ d = p ∨ d = q ∨ d = p*q := by
  have h2p : 2 ≤ p := hp.1
  have pp : 0 < p := by omega
  rcases prime_dvd_mul p hp d s ⟨q, h⟩ with hpd | hps
  · obtain ⟨t, ht⟩ := hpd
    have tsq : t*s = q := Nat.eq_of_mul_eq_mul_left pp (by rw [← h, ht]; nr)
    rcases hq.2 t ⟨s, tsq.symm⟩ with g | g
    · right; left; rw [g, Nat.mul_one] at ht; omega
    · right; right; right; rw [g] at ht; omega
  · obtain ⟨t, ht⟩ := hps
    have dtq : d*t = q := Nat.eq_of_mul_eq_mul_left pp (by rw [← h, ht]; nr)
    rcases hq.2 d ⟨t, dtq.symm⟩ with g | g
    · left; omega
    · right; right; omega

/-- The empty prime layer. -/
theorem prime_layer_empty (p c x y : Nat) (hp : Prime1 p) (h4 : p % 4 = 1)
    (hc : 1 ≤ c) (hq : Prime1 (p + 4*c)) (hx : 0 < x) (hy : 0 < y)
    (he : p*(x+y+c) = 4*x*y) : False := by
  have h2p : 2 ≤ p := hp.1
  have pp : 0 < p := by omega
  have hq4 : (p + 4*c) % 4 = 1 := by omega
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
  rcases div_prime_pair p (p+4*c) D E hp hq hDE with g1 | g2 | g3 | g4
  · omega
  · omega
  · omega
  · have m1 : (p*(p+4*c)) % 4 = 1 := by
      rw [Nat.mul_mod p (p+4*c) 4, h4, hq4]; try omega
    omega

/-- The campaign form: a prime one mod twenty four has no prime
    layer. -/
theorem prime_layer_campaign (p c x y : Nat) (hp : Prime1 p) (h24 : p % 24 = 1)
    (hc : 1 ≤ c) (hq : Prime1 (p + 4*c)) (hx : 0 < x) (hy : 0 < y)
    (he : p*(x+y+c) = 4*x*y) : False :=
  prime_layer_empty p c x y hp (by omega) hc hq hx hy he

#print axioms dvd_le
#print axioms divmod_exist
#print axioms prime_dvd_mul
#print axioms div_prime_pair
#print axioms prime_layer_empty
#print axioms prime_layer_campaign

end Nine.Prime
