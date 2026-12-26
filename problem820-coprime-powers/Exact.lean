/- A simultaneous version of the order criterion in Erdos820. -/
namespace Exact820
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

def P : Nat := 9538864545210

private theorem localDiv {p n : Nat} {x : Nat} (hp : 0<p)
    (tab : ∀ i < p, i^241 % p=i) (hn : 240 ∣ n) : p ∣ x*(x^n-1) := by
  have e : x^241%p=x%p := by rw [Nat.pow_mod]; exact tab _ (Nat.mod_lt _ hp)
  have law (j : Nat) : x^(240*j+1)%p=x%p := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [show 240*(j+1)+1=240*j+1+240 by omega, Nat.pow_add, Nat.mul_mod,ih,
          ← Nat.mul_mod, Nat.mul_comm, ← Nat.pow_succ]
      exact e
  obtain ⟨j,rfl⟩ := hn
  have he := law j
  have ht := Nat.div_add_mod (x^(240*j+1)) p
  have hu := Nat.div_add_mod x p
  rw [Nat.mul_sub_left_distrib,Nat.mul_one,Nat.mul_comm x,← Nat.pow_succ]
  rw [show x^(240*j+1)-x=p*(x^(240*j+1)/p)-p*(x/p) by omega]
  exact Nat.dvd_sub (Nat.dvd_mul_right _ _) (Nat.dvd_mul_right _ _)

private theorem full {n : Nat} (x : Nat) (hn : 240 ∣ n) : P ∣ x*(x^n-1) := by
  have h2 : 2 ∣ x*(x^n-1) := by
    apply localDiv (by decide) (by decide +kernel) hn
  have m2 : 2 ∣ x*(x^n-1) :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (m := 1) (n := 2) (by decide) (Nat.one_dvd _) h2
  have h3 : 3 ∣ x*(x^n-1) := by
    apply localDiv (by decide) (by decide +kernel) hn
  have m3 : 6 ∣ x*(x^n-1) :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (m := 2) (n := 3) (by decide) m2 h3
  have h5 : 5 ∣ x*(x^n-1) := by
    apply localDiv (by decide) (by decide +kernel) hn
  have m5 : 30 ∣ x*(x^n-1) :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (m := 6) (n := 5) (by decide) m3 h5
  have h7 : 7 ∣ x*(x^n-1) := by
    apply localDiv (by decide) (by decide +kernel) hn
  have m7 : 210 ∣ x*(x^n-1) :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (m := 30) (n := 7) (by decide) m5 h7
  have h11 : 11 ∣ x*(x^n-1) := by
    apply localDiv (by decide) (by decide +kernel) hn
  have m11 : 2310 ∣ x*(x^n-1) :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (m := 210) (n := 11) (by decide) m7 h11
  have h13 : 13 ∣ x*(x^n-1) := by
    apply localDiv (by decide) (by decide +kernel) hn
  have m13 : 30030 ∣ x*(x^n-1) :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (m := 2310) (n := 13) (by decide) m11 h13
  have h17 : 17 ∣ x*(x^n-1) := by
    apply localDiv (by decide) (by decide +kernel) hn
  have m17 : 510510 ∣ x*(x^n-1) :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (m := 30030) (n := 17) (by decide) m13 h17
  have h31 : 31 ∣ x*(x^n-1) := by
    apply localDiv (by decide) (by decide +kernel) hn
  have m31 : 15825810 ∣ x*(x^n-1) :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (m := 510510) (n := 31) (by decide) m17 h31
  have h41 : 41 ∣ x*(x^n-1) := by
    apply localDiv (by decide) (by decide +kernel) hn
  have m41 : 648858210 ∣ x*(x^n-1) :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (m := 15825810) (n := 41) (by decide) m31 h41
  have h61 : 61 ∣ x*(x^n-1) := by
    apply localDiv (by decide) (by decide +kernel) hn
  have m61 : 39580350810 ∣ x*(x^n-1) :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (m := 648858210) (n := 61) (by decide) m41 h61
  have h241 : 241 ∣ x*(x^n-1) := by
    apply localDiv (by decide) (by decide +kernel) hn
  have m241 : 9538864545210 ∣ x*(x^n-1) :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (m := 39580350810) (n := 241) (by decide) m61 h241
  exact m241

theorem forced {k l n : Nat} (hn : 240 ∣ n) (hc : Nat.Coprime (k^n-1) (l^n-1)) :
    P ∣ k*l := by
  have a := Nat.dvd_mul_left_of_dvd (full k hn) l
  have b := Nat.dvd_mul_left_of_dvd (full l hn) k
  rw [Nat.mul_left_comm, ← Nat.mul_assoc] at a
  rw [← Nat.mul_assoc] at b
  have d := Nat.dvd_gcd a b
  rw [Nat.gcd_mul_left,hc.gcd_eq_one,Nat.mul_one] at d
  exact d

private theorem strip : ∀ i < 1296, ¬ (3088505+i) ∣ P := by decide +kernel

theorem lower {k l n : Nat} (hn : 240 ∣ n) (hk : 0 < k) (hkl : k < l)
    (hc : Nat.Coprime (k^n-1) (l^n-1)) : 3089801 ≤ l := by
  have d := forced hn hc
  have hl : 0 < l := by omega
  have hp := Nat.mul_pos hk hl
  have he := Nat.le_of_dvd hp d
  have hll := Nat.mul_le_mul_right l (Nat.le_of_lt hkl)
  by_cases h : 3089801 ≤ l
  · exact h
  have hm := Nat.mul_le_mul (show l ≤ 3089801 by omega) (show l ≤ 3089801 by omega)
  have ht : k*l < 2*P := Nat.lt_of_le_of_lt (Nat.le_trans hll hm) (by decide)
  have eq := Nat.eq_of_dvd_of_lt_two_mul (by omega) d ht
  by_cases he' : l < 3088505
  · have hm' := Nat.mul_le_mul (show l ≤ 3088505 by omega) (show l ≤ 3088505 by omega)
    have hh : 3088505*3088505 < P := by decide
    omega
  · have hw := strip (l-3088505) (by omega)
    rw [show 3088505+(l-3088505)=l by omega] at hw
    exact (hw ⟨k,by rw [← eq,Nat.mul_comm]⟩).elim

theorem H240 :
    (∃ k : Nat, 0 < k ∧ k < 3089801 ∧ Nat.Coprime (k^240-1) (3089801^240-1)) ∧
    (∀ k l : Nat, 0 < k → k < l → Nat.Coprime (k^240-1) (l^240-1) → 3089801 ≤ l) :=
  ⟨⟨3087210, by decide, by decide, by decide +kernel⟩,
    fun _ _ => lower (Nat.dvd_refl _)⟩
#print axioms forced
#print axioms lower
#print axioms H240
end Exact820
