/- Prime support is expressed by quantifying over prime divisors.
Only the inclusions from the larger endpoints to the smaller are needed. -/
namespace Middle850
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


def Supported (a b : Nat) := ∀ p, Prime p → p ∣ b → p ∣ a

private theorem plus (x j : Nat) (hx : 1 ≤ x) :
    ∃ c, (x+1)^(2*j+1)+1 = (x+2)*(2*j+1+(x+2)*c) := by
  induction j with
  | zero => exact ⟨0, by grind⟩
  | succ j ih =>
    obtain ⟨c,hc⟩ := ih
    obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le hx
    refine ⟨c + u + x*(2*j+(x+2)*c), ?_⟩
    rw [show 2*(j+1)+1=2*j+1+2 by omega, Nat.pow_add]
    grind

private theorem minus (x k : Nat) :
    ∃ c, (x+1)^k = 1+x*(k+x*c) := by
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    obtain ⟨c,h⟩ := ih
    refine ⟨c + k + x*c, ?_⟩
    rw [Nat.pow_succ,h]
    grind

private theorem force {a x p y c : Nat} (hp : Prime p)
    (hs : Supported a y) (hax : a ∣ x)
    (h : p+x*c ∣ y) : p ∣ x := by
  obtain ⟨q,hq,hd⟩ := factor (p+x*c) (by have := hp.1; omega)
  have hqx := Nat.dvd_trans (hs q hq (Nat.dvd_trans hd h)) hax
  have e := (Nat.dvd_add_iff_left (Nat.dvd_trans hqx (Nat.dvd_mul_right x c))).mpr hd
  rcases hp.2 q e with e|e
  · have := hq.1; omega
  · rw [← e]; exact hqx

private theorem odd_case {x y k : Nat} (hx : 1 ≤ x) (hk : 2 ≤ k)
    (ho : k%2=1) (h : y+1=(x+1)^k)
    (hl : Supported x y) (hr : Supported (x+2) (y+2)) : False := by
  obtain ⟨p,hp,r,he⟩ := factor k hk
  have hp2 := hp.1
  have po : p%2=1 := by rw [he,Nat.mul_mod] at ho; by_cases e : p%2=0 <;> simp_all only [e, Nat.zero_mul, Nat.zero_mod] <;> omega
  have ro : r%2=1 := by rw [he,Nat.mul_mod] at ho; by_cases e : r%2=0 <;> simp_all only [e, Nat.mul_zero, Nat.zero_mod] <;> omega
  obtain ⟨d,hd⟩ := minus x r
  let z := x*(r+x*d)
  have hz : 1 ≤ z := Nat.mul_pos hx (by omega)
  have hz1 : (x+1)^r=z+1 := by unfold z; omega
  have hz2 : x+2 ∣ z+2 := by
    obtain ⟨c,hc⟩ := plus x (r/2) hx
    rw [show 2*(r/2)+1=r by omega,hz1] at hc
    exact ⟨_,hc⟩
  rw [he,Nat.mul_comm p r,Nat.pow_mul,hz1] at h
  obtain ⟨b,hb⟩ := minus z p
  obtain ⟨c,hc⟩ := plus z (p/2) hz
  rw [show 2*(p/2)+1=p by omega] at hc
  have h1 := force hp hl (show x ∣ z from Nat.dvd_mul_right _ _)
    (show p+z*b ∣ y from ⟨z, by rw [Nat.mul_comm]; omega⟩)
  have h2 := force hp hr hz2
    (show p+(z+2)*c ∣ y+2 from ⟨z+2, by rw [Nat.mul_comm]; omega⟩)
  have := Nat.le_of_dvd (show 0 < 2 by decide) ((Nat.dvd_add_iff_right h1).mpr h2)
  omega

theorem no_middle_power {x y k : Nat} (hx : 1 ≤ x) (hk : 2 ≤ k)
    (h : y+1=(x+1)^k) (hl : Supported x y) (hr : Supported (x+2) (y+2)) :
    False := by
  by_cases ho : k%2=1
  · exact odd_case hx hk ho h hl hr
  have he : k=2*(k/2) := by omega
  have hm : ∃ c, y+2=2+(x+2)*c := by
    have eq : (x+1)^2=x*(x+2)+1 := by grind
    rw [he,Nat.pow_mul,eq] at h
    obtain ⟨c,hc⟩ := minus (x*(x+2)) (k/2)
    refine ⟨x*(k/2+x*(x+2)*c), ?_⟩
    grind
  have hy : 2 < y+2 := by
    obtain ⟨c,hc⟩ := minus x k
    have := Nat.mul_le_mul hx (show 2 ≤ k+x*c by omega)
    omega
  have only (q : Nat) (hq : Prime q) (hd : q ∣ y+2) : q = 2 := by
    obtain ⟨c,hc⟩ := hm
    have hh := hr q hq hd
    rw [hc] at hd
    have := Nat.le_of_dvd (show 0<2 by decide)
      ((Nat.dvd_add_iff_left (Nat.dvd_trans hh (Nat.dvd_mul_right (x+2) c))).mpr hd)
    have := hq.1
    omega
  obtain ⟨p,hp,hpd⟩ := factor (y+2) (by omega)
  rw [only p hp hpd] at hpd
  obtain ⟨v,hv⟩ := hpd
  obtain ⟨q,hq,hqd⟩ := factor v (by omega)
  rw [only q hq (Nat.dvd_trans hqd (show v ∣ y+2 by rw [hv]; exact Nat.dvd_mul_left _ _))] at hqd
  obtain ⟨w,hw⟩ := hqd
  rw [he,Nat.mul_comm 2,Nat.pow_mul,Nat.pow_two] at h
  let a := (x+1)^(k/2)
  have h4 : a*a%4=3 := by unfold a; omega
  rw [Nat.mul_mod] at h4
  have : a%4=0 ∨ a%4=1 ∨ a%4=2 ∨ a%4=3 := by omega
  rcases this with e|e|e|e <;> rw [e] at h4 <;> contradiction
#print axioms no_middle_power
end Middle850
