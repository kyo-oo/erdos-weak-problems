import Middle
namespace Middle850
set_option maxHeartbeats 2600000
private theorem cop {p k : Nat} (hp : Prime p) (hk : ¬ p ∣ k) : p.Coprime k := by
  rcases hp.2 _ (Nat.gcd_dvd_left p k) with h|h
  · exact h
  · exact (hk (h ▸ Nat.gcd_dvd_right p k)).elim

private theorem factor (n : Nat) (h : 2 ≤ n) : ∃ p, Prime p ∧ p ∣ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn : Prime n
    · exact ⟨n, hn, Nat.dvd_refl _⟩
    unfold Prime at hn
    have ex : ∃ d, d ∣ n ∧ d ≠ 1 ∧ d ≠ n := by
      apply Classical.byContradiction
      intro e
      apply hn
      refine ⟨h, fun d hd => ?_⟩
      by_cases h1 : d = 1
      · exact .inl h1
      · exact .inr (Classical.byContradiction fun h2 => e ⟨d, hd, h1, h2⟩)
    obtain ⟨d, hd, h1, h2⟩ := ex
    have h3 := Nat.le_of_dvd (by omega) hd
    have h4 : d ≠ 0 := by intro e; subst d; simp at hd; omega
    obtain ⟨p, hp, hpd⟩ := ih d (by omega) (by omega)
    exact ⟨p, hp, Nat.dvd_trans hpd hd⟩



private theorem force {a x p y c : Nat} (hp : Prime p)
    (hs : Supported a y) (hax : a ∣ x)
    (h : p+x*c ∣ y) : p ∣ x := by
  obtain ⟨q,hq,hd⟩ := factor (p+x*c) (by have := hp.1; omega)
  have hqx := Nat.dvd_trans (hs q hq (Nat.dvd_trans hd h)) hax
  have e := (Nat.dvd_add_iff_left (Nat.dvd_trans hqx (Nat.dvd_mul_right x c))).mpr hd
  rcases hp.2 q e with e|e
  · have := hq.1; omega
  · rw [← e]; exact hqx


private theorem plusLift (x j : Nat) (hx : 1 ≤ x) :
    ∃ c d, (x+1)^(2*j+1)+1 = (x+2)*(2*j+1+(x+2)*c) ∧
      c+j*(2*j+1)=(x+2)*d ∧ (c=0 → j=0 ∨ (j=1 ∧ x=1)) := by
  induction j with
  | zero => exact ⟨0,0, by grind⟩
  | succ j ih =>
    obtain ⟨c,d,hc,hd,_⟩ := ih
    obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le hx
    refine ⟨c + u + x*(2*j+(x+2)*c), d+2*j+1+x*c, ?_, ?_, ?_⟩
    · rw [show 2*(j+1)+1=2*j+1+2 by omega, Nat.pow_add]
      grind
    · grind
    · have := Nat.mul_le_mul_right (2*j+(x+2)*c) hx
      omega

private theorem minusLift (x k : Nat) :
    ∃ c d, (x+1)^k = 1+x*(k+x*c) ∧ 2*c+k=k*k+x*d ∧ (c=0 → k≤1) := by
  induction k with
  | zero => exact ⟨0,0, by simp⟩
  | succ k ih =>
    obtain ⟨c,d,h,g,_⟩ := ih
    refine ⟨c + k + x*c,d+2*c, ?_, ?_, by omega⟩
    · rw [Nat.pow_succ,h]
      grind
    · grind

private theorem vanish {x y p c : Nat} (hp : Prime p) (hs : Supported x y)
    (hx : 0<x) (h : p+x*c ∣ y) (hc : p ∣ c) : c=0 := by
  obtain ⟨d,hd⟩ := hc
  by_cases he : d=0
  · rw [hd,he,Nat.mul_zero]
  have hh : 0<x*d := Nat.mul_pos hx (by omega)
  obtain ⟨q,hq,hdiv⟩ := factor (x*d+1) (by omega)
  have eq : p+x*c=p*(x*d+1) := by grind
  have hn := hs q hq (Nat.dvd_trans hdiv (Nat.dvd_trans
    (show x*d+1 ∣ p+x*c by rw [eq]; exact Nat.dvd_mul_left _ _) h))
  have := Nat.dvd_one.mp ((Nat.dvd_add_iff_right (Nat.dvd_mul_right_of_dvd hn d)).mpr hdiv)
  have := hq.1
  omega

theorem plus_odd_prime {x p : Nat} (hp : Prime p) (ho : p%2=1) (hx : 1≤x)
    (hs : Supported (x+2) ((x+1)^p+1)) : x=1 ∧ p=3 := by
  obtain ⟨c,d,hc,g,hz⟩ := plusLift x (p/2) hx
  rw [show 2*(p/2)+1=p by omega] at hc g
  have h : p+(x+2)*c ∣ (x+1)^p+1 := by rw [hc]; exact Nat.dvd_mul_left _ _
  have hpx := force hp hs (Nat.dvd_refl _) h
  have hd := (Nat.dvd_add_iff_left (Nat.dvd_mul_left p (p/2))).mpr
    (show p ∣ c+p/2*p by rw [g]; exact Nat.dvd_mul_right_of_dvd hpx _)
  have := hz (vanish hp hs (by omega) h hd)
  have := hp.1
  omega

theorem minus_odd_prime {x p y : Nat} (hp : Prime p) (ho : p%2=1) (hx : 1≤x)
    (he : y+1=(x+1)^p) (hs : Supported x y) : False := by
  obtain ⟨c,d,hc,g,hz⟩ := minusLift x p
  have h : p+x*c ∣ y := ⟨x, by rw [Nat.mul_comm]; omega⟩
  have hpx := force hp hs (Nat.dvd_refl _) h
  have hd := (Nat.dvd_add_iff_left (Nat.dvd_refl p)).mpr
    (show p ∣ 2*c+p by rw [g]; exact Nat.dvd_add (Nat.dvd_mul_right _ _) (Nat.dvd_mul_right_of_dvd hpx _))
  have co : Nat.Coprime 2 p := by rw [Nat.coprime_iff_gcd_eq_one,Nat.gcd_rec,ho]; decide
  have := hz (vanish hp hs hx h (co.symm.dvd_of_dvd_mul_left hd))
  have := hp.1
  omega

#print axioms plus_odd_prime
#print axioms minus_odd_prime
end Middle850
