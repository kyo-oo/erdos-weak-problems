/- The signed numerator is the difference of two Boolean-selected subsums.
Allowing overlap includes zero coefficients by cancellation. -/
namespace Switch317

def Common (n L : Nat) := ∀ k, 0 < k → k ≤ n → k ∣ L
def Least (n L : Nat) := 0 < L ∧ Common n L ∧ ∀ D, Common n D → L ∣ D
def sub (L : Nat) (a : Nat → Bool) : Nat → Nat
  | 0 => 0
  | k+1 => sub L a k + if a (k+1) then L/(k+1) else 0
def Hit (n : Nat) := ∃ L a b, Least n L ∧ sub L a n = sub L b n + 1

def Prime (p : Nat) := 2 ≤ p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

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

private theorem commonExists (n : Nat) : ∃ D, 0 < D ∧ Common n D := by
  induction n with
  | zero => exact ⟨1, by decide, by intro k hk h; omega⟩
  | succ n ih =>
    obtain ⟨D,hD,c⟩ := ih
    refine ⟨D*(n+1), Nat.mul_pos hD (by omega), fun k hk h => ?_⟩
    by_cases e : k = n+1
    · subst k; exact Nat.dvd_mul_left _ _
    · exact Nat.dvd_trans (c k hk (by omega)) (Nat.dvd_mul_right _ _)

private theorem largePrime (B : Nat) : ∃ p, Prime p ∧ B < p := by
  obtain ⟨D,hD,c⟩ := commonExists B
  obtain ⟨p,hp,hd⟩ := factor (D+1) (by omega)
  refine ⟨p,hp,?_⟩
  have h := hp.1
  by_cases e : p ≤ B
  · have := Nat.dvd_one.mp ((Nat.dvd_add_iff_right (c p (by omega) e)).mpr hd)
    omega
  · omega

private theorem isolate {p L n : Nat} (hp : Prime p) (h : n < 2*p)
    (hc : Common n L) (hd : p ∣ L) (a : Nat → Bool) :
    ∃ x, sub L a n = p*x ∨ sub L a n = p*x + L/p := by
  have hh (k : Nat) (hk : k ≤ n) :
      ∃ x, sub L a k = p*x + (if p ≤ k ∧ a p then L/p else 0) := by
    have h0 := hp.1
    induction k with
    | zero => exact ⟨0, by simp [sub, show ¬ p ≤ 0 by omega]⟩
    | succ k ih =>
      obtain ⟨x,hx⟩ := ih (by omega)
      rw [sub,hx]
      by_cases e : k+1 = p
      · subst p
        exact ⟨x, by simp [show ¬ k+1 ≤ k by omega]⟩
      have hne : ¬ p ∣ k+1 := fun d => e (Nat.eq_of_dvd_of_lt_two_mul (by omega) d (by omega))
      have hdiv := Nat.mul_div_cancel' (hc (k+1) (by omega) hk)
      obtain ⟨z,hz⟩ := (cop hp hne).dvd_of_dvd_mul_left (hdiv.symm ▸ hd : p ∣ (k+1)*(L/(k+1)))
      simp only [show (p ≤ k+1) ↔ (p ≤ k) by omega, hz]
      cases a (k+1) with
      | false => exact ⟨x, by simp⟩
      | true => exact ⟨x+z, by simp only [if_true, Nat.mul_add]; omega⟩
  obtain ⟨x,hx⟩ := hh n (by omega)
  refine ⟨x, ?_⟩
  split at hx <;> omega

private theorem unit {p L n : Nat} (hp : Prime p) (h : n < 2*p)
    (hc : Common n L) (hd : p ∣ L) (a b : Nat → Bool)
    (e : sub L a n = sub L b n + 1) : L/p % p = 1 ∨ L/p % p + 1 = p := by
  obtain ⟨x,hx⟩ := isolate hp h hc hd a
  obtain ⟨y,hy⟩ := isolate hp h hc hd b
  have h0 := hp.1
  have aux : (sub L a n) % p = (sub L b n + 1) % p := by rw [e]
  rcases hx with hx|hx <;> rcases hy with hy|hy <;>
    rw [hx,hy] at aux <;>
    simp only [Nat.add_assoc, Nat.mul_add_mod, Nat.mul_mod_right, Nat.mod_eq_of_lt (show 1 < p by omega)] at aux
  · omega
  · have h1 := Nat.mod_lt (L/p) (by omega : p > 0)
    rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < p by omega)] at aux
    have h2 := Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero aux.symm)
    omega
  · omega
  · have : p*x = p*y + 1 := by omega
    have e' := (Nat.dvd_add_iff_right (Nat.dvd_mul_right p y)).mpr (show p ∣ p*y+1 by rw [← this]; exact Nat.dvd_mul_right _ _)
    have := Nat.dvd_one.mp e'
    omega

private theorem cross {p : Nat} (hp : 2 ≤ p) : ∃ a, 2^a < p ∧ p ≤ 2^(a+1) := by
  have aux (s : Nat) (h : p ≤ 2^s) : ∃ a, 2^a < p ∧ p ≤ 2^(a+1) := by
    induction s with
    | zero => simp at h; omega
    | succ s ih =>
      by_cases hs : p ≤ 2^s
      · exact ih hs
      · exact ⟨s,by omega,h⟩
  exact aux p (Nat.le_of_lt Nat.lt_two_pow_self)

private theorem change {a L D : Nat} (hL : Least (2^(a+1)-1) L)
    (hD : Least (2^(a+1)) D) : D = 2*L := by
  have hq := Nat.two_pow_pos (a+1)
  have hpow := Nat.pow_succ 2 a
  have hdl := hL.2.2 D (fun k hk h => hD.2.1 k hk (by omega))
  have hld : D ∣ 2*L := by
    apply hD.2.2
    intro k hk h
    by_cases e : k = 2^(a+1)
    · rw [e,hpow,Nat.mul_comm (2^a)]
      exact Nat.mul_dvd_mul_left 2 (hL.2.1 _ (Nat.two_pow_pos _) (by have := Nat.two_pow_pos a; omega))
    · exact Nat.dvd_trans (hL.2.1 k hk (by omega)) (Nat.dvd_mul_left _ _)
  obtain ⟨u,hu⟩ := hdl
  have hqu := hD.2.1 _ hq (Nat.le_refl _)
  rw [hu] at hqu
  have hnu : ¬ 2 ∣ u → 2^(a+1) ∣ L := by
    intro h
    have hc : Nat.Coprime 2 u := by
      rw [Nat.coprime_iff_gcd_eq_one,Nat.gcd_rec]
      rw [show u%2 = 1 by
        have h0 : u%2 ≠ 0 := fun e => h (Nat.dvd_of_mod_eq_zero e)
        omega]
      decide
    exact (hc.pow_left _).dvd_of_dvd_mul_right hqu
  by_cases he : 2 ∣ u
  · apply Nat.dvd_antisymm hld
    rw [hu,Nat.mul_comm 2 L]
    exact Nat.mul_dvd_mul_left _ he
  have common : Common (2^(a+1)-1) (L/2) := by
    intro k hk h
    obtain ⟨v,hv⟩ := hL.2.1 k hk h
    have hev : 2 ∣ v := by
      apply Classical.byContradiction
      intro hn
      have hc : Nat.Coprime 2 v := by
        rw [Nat.coprime_iff_gcd_eq_one,Nat.gcd_rec]
        have h0 : v%2 ≠ 0 := fun e => hn (Nat.dvd_of_mod_eq_zero e)
        rw [show v%2 = 1 by omega]
        decide
      have hdiv := hnu he
      rw [hv] at hdiv
      have := Nat.le_of_dvd hk ((hc.pow_left _).dvd_of_dvd_mul_right hdiv)
      omega
    rw [hv,Nat.mul_div_assoc _ hev]
    exact Nat.dvd_mul_right _ _
  have hpos := hL.1
  have h2 := Nat.le_of_dvd hpos (hnu he)
  have := Nat.le_of_dvd (show 0 < L/2 by have := Nat.two_pow_pos a; omega) (hL.2.2 _ common)
  omega

theorem consecutive {a p : Nat} (hp : Prime p) (hb : 5 ≤ p)
    (h1 : 2^a < p) (h2 : p < 2^(a+1)) :
    ¬ (Hit (2^(a+1)-1) ∧ Hit (2^(a+1))) := by
  rintro ⟨⟨L,x,y,hL,e⟩,⟨D,z,w,hD,f⟩⟩
  have hs := Nat.pow_succ 2 a
  have hd := hL.2.1 p (by omega) (by omega)
  have u := unit hp (by omega) hL.2.1 hd x y e
  have v := unit hp (by omega) hD.2.1 (hD.2.1 p (by omega) (by omega)) z w f
  rw [change hL hD,Nat.mul_div_assoc _ hd, Nat.mul_mod, Nat.mod_eq_of_lt (show 2 < p by omega)] at v
  rcases u with u|u
  · rw [u,Nat.mod_eq_of_lt (show 2*1 < p by omega)] at v
    omega
  · rw [Nat.mod_eq_sub_mod (show 2*(L/p%p) ≥ p by omega),
        Nat.mod_eq_of_lt (show 2*(L/p%p)-p < p by omega)] at v
    omega

theorem infinitely_many_exclusions (B : Nat) :
    ∃ n, B < n ∧ ¬ Hit n := by
  obtain ⟨p,hp,hb⟩ := largePrime (B+5)
  obtain ⟨a,h1,h2⟩ := cross hp.1
  have ht : p < 2^(a+1) := by
    have hs := Nat.pow_succ 2 a
    have he : p ≠ 2^(a+1) := by
      intro e
      have hd : 2 ∣ p := by rw [e,hs]; exact Nat.dvd_mul_left _ _
      have := hp.2 _ hd
      omega
    omega
  by_cases e : Hit (2^(a+1)-1)
  · exact ⟨2^(a+1),by omega,fun f => consecutive hp (by omega) h1 ht ⟨e,f⟩⟩
  · exact ⟨2^(a+1)-1,by omega,e⟩
#print axioms consecutive
#print axioms infinitely_many_exclusions
end Switch317
