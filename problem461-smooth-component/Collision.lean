/- Equality of smooth components in an interval of length t.
If x=s*u and y=s*v with u,v t-rough and 0<y-x<t then s<t,
so s is automatically t-smooth. Thus this encoding needs no table
of primes and no factorization algorithm. -/
namespace Collision461
def Common (n L : Nat) := ∀ k, 0 < k → k ≤ n → k ∣ L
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


def Rough (t u : Nat) := ∀ p, Prime p → p<t → ¬ p ∣ u

def Match (t x y : Nat) :=
  ∃ s u v, 0<s ∧ x=s*u ∧ y=s*v ∧ Rough t u ∧ Rough t v

def Period (t N : Nat) := ∀ x y, 0<x → x<y → y<x+t →
  (Match t x y ↔ Match t (x+N) (y+N))

def Divisors (t N : Nat) :=
  ∀ s, 0<s → 2*s<t → ∀ p, Prime p → p<t → s*p ∣ N

private theorem two : Prime 2 := by
  refine ⟨by decide,fun d hd => ?_⟩
  have := Nat.le_of_dvd (by decide) hd
  have h : d ≠ 0 := by intro e; subst d; contradiction
  omega

private theorem small {t s u v : Nat} (ht : 2<t) (hu : Rough t u) (hv : Rough t v)
    (h : s*u<s*v) : s*u+2*s ≤ s*v := by
  have h1 := hu _ two ht
  have h2 := hv _ two ht
  have := Nat.lt_of_mul_lt_mul_left h
  have he := Nat.mul_le_mul_left s (show u+2 ≤ v by omega)
  rw [Nat.mul_add,Nat.mul_comm s 2] at he
  exact he

private theorem equiv {t N s : Nat} (hd : Divisors t N) (hs : 0<s)
    (hst : 2*s<t) {u v : Nat} (he : s*u+N=s*v) :
    Rough t u ↔ Rough t v := by
  have h (p : Nat) (hp : Prime p) (hl : p<t) : p ∣ u ↔ p ∣ v := by
    have hz := Nat.dvd_add_iff_left (k:=s*p) (m:=s*u) (hd s hs hst p hp hl)
    rw [he] at hz
    exact ⟨fun h => Nat.dvd_of_mul_dvd_mul_left hs (hz.mp (Nat.mul_dvd_mul_left _ h)),
      fun h => Nat.dvd_of_mul_dvd_mul_left hs (hz.mpr (Nat.mul_dvd_mul_left _ h))⟩
  exact ⟨fun hu p hp hl dv => hu p hp hl ((h p hp hl).mpr dv),
    fun hv p hp hl du => hv p hp hl ((h p hp hl).mp du)⟩

private theorem enough {t N : Nat} (ht : 2<t) (hd : Divisors t N) : Period t N := by
  intro x y hx hxy hy
  constructor
  · rintro ⟨s,u,v,hs,hu,hv,ru,rv⟩
    have := small ht ru rv (by omega : s*u<s*v)
    have hst : 2*s<t := by omega
    obtain ⟨z,hz⟩ := Nat.dvd_trans (Nat.dvd_mul_right s 2) (hd s hs hst 2 two ht)
    have eu : s*u+N=s*(u+z) := by rw [Nat.mul_add,hz]
    have ev : s*v+N=s*(v+z) := by rw [Nat.mul_add,hz]
    exact ⟨s,u+z,v+z,hs,by omega,by omega,(equiv hd hs hst eu).mp ru,(equiv hd hs hst ev).mp rv⟩
  · rintro ⟨s,u,v,hs,hu,hv,ru,rv⟩
    have := small ht ru rv (by omega : s*u<s*v)
    have hst : 2*s<t := by omega
    have hz := Nat.dvd_trans (Nat.dvd_mul_right s 2) (hd s hs hst 2 two ht)
    obtain ⟨a,ha⟩ := (Nat.dvd_add_iff_left hz).mpr (show s ∣ x+N from ⟨u,hu⟩)
    obtain ⟨b,hb⟩ := (Nat.dvd_add_iff_left hz).mpr (show s ∣ y+N from ⟨v,hv⟩)
    rw [ha] at hu
    rw [hb] at hv
    exact ⟨s,a,b,hs,ha,hb,(equiv hd hs hst hu).mpr ru,(equiv hd hs hst hv).mpr rv⟩

private theorem signed (a b : Nat) :
    ∃ i j, a*i=b*j+Nat.gcd a b ∨ b*j=a*i+Nat.gcd a b := by
  induction a using Nat.strongRecOn generalizing b with
  | ind a ih =>
    by_cases e : a=0
    · subst a; exact ⟨0,1,.inr (by simp)⟩
    obtain ⟨i,j,h⟩ := ih (b%a) (Nat.mod_lt _ (by omega)) a
    have hd := Nat.div_add_mod b a
    rw [Nat.gcd_rec]
    refine ⟨j+b/a*i,i,?_⟩
    rcases h with h|h
    · right
      calc b*i = (a*(b/a)+b%a)*i := by rw [hd]
           _ = _ := by rw [Nat.add_mul,h]; grind
    · left
      rw [show b*i=a*(b/a)*i+b%a*i by rw [← Nat.add_mul,hd]]
      grind

private theorem rough_coprime {t u : Nat} (hr : Rough t u) (s : Nat)
    (hs : 0<s) (hst : s<t) : Nat.Coprime s u := by
  have h := Nat.gcd_dvd_left s u
  have hh := Nat.le_of_dvd hs h
  have hg : Nat.gcd s u ≠ 0 := by intro e; rw [e] at h; simp at h; omega
  by_cases he : Nat.gcd s u = 1
  · exact he
  obtain ⟨q,hq,hqd⟩ := factor (Nat.gcd s u) (by omega)
  have := Nat.le_of_dvd (by omega) hqd
  exact (hr q hq (by omega) (Nat.dvd_trans hqd (Nat.gcd_dvd_right s u))).elim

private theorem force {t N : Nat} (ht : 2<t) (per : Period t N)
    (s : Nat) (hs : 0<s) (hst : 2*s<t) (hsN : s ∣ N)
    (p : Nat) (hp : Prime p) (hpt : p<t) : s*p ∣ N := by
  obtain ⟨M,hM⟩ := hsN
  by_cases e : p ∣ M
  · rw [hM]; exact Nat.mul_dvd_mul_left s e
  exfalso
  have co := cop hp e
  obtain ⟨i,j,he⟩ := signed M p
  rw [co.symm.gcd_eq_one] at he
  obtain ⟨D,hD,hc⟩ := commonExists t
  let a := 2*D-1
  let b := 2*D+1
  have hab : b=a+2 := by unfold a b; omega
  have hbase (q : Nat) (hq : Prime q) (hqt : q<t) : q ∣ 2*D :=
    Nat.dvd_mul_left_of_dvd (hc q (by have := hq.1; omega) (by omega)) _
  have ra : Rough t a := by
    intro q hq hqt d
    have hh := Nat.dvd_sub (hbase q hq hqt) d
    rw [show 2*D-a=1 by unfold a; omega] at hh
    have := Nat.dvd_one.mp hh
    have := hq.1
    omega
  have rb : Rough t b := by
    intro q hq hqt d
    have := Nat.dvd_one.mp ((Nat.dvd_add_iff_right (hbase q hq hqt)).mpr d)
    have := hq.1
    omega
  have hxy : s*b=s*a+2*s := by rw [hab,Nat.mul_add,Nat.mul_comm s 2]
  have hx : 0<s*a := Nat.mul_pos hs (by unfold a; omega)
  have iter (j : Nat) : Match t (s*a+j*N) (s*b+j*N) := by
    induction j with
    | zero => simp only [Nat.zero_mul,Nat.add_zero]; exact ⟨s,a,b,hs,rfl,rfl,ra,rb⟩
    | succ j ih =>
      rw [Nat.succ_mul,← Nat.add_assoc,← Nat.add_assoc]
      exact (per _ _ (by omega) (by omega) (by omega)).mp ih
  obtain ⟨d,u,v,hd,hu,hv,ru,rv⟩ := iter i
  have hsm := small ht ru rv (by omega : d*u<d*v)
  have hds : d ≤ s := by omega
  have kill (w : Nat) (hr : Rough t w) (hdiv : s*p ∣ d*w) : False := by
    have hco := ((rough_coprime hr s hs (by omega)).symm.mul_right
      (rough_coprime hr p (by have := hp.1; omega) hpt).symm).symm
    have hle := Nat.le_of_dvd hd (hco.dvd_of_dvd_mul_right hdiv)
    have hge := Nat.mul_le_mul_left s hp.1
    rw [Nat.mul_comm s 2] at hge
    omega
  have hsum : i*N=s*(M*i) := by rw [hM]; grind
  have hd2 := hbase p hp hpt
  rcases he with he|he
  · apply kill u ru
    rw [← hu,hsum,← Nat.mul_add]
    apply Nat.mul_dvd_mul_left
    rw [show a+M*i=2*D+p*j by unfold a; omega]
    exact Nat.dvd_add hd2 (Nat.dvd_mul_right _ _)
  · apply kill v rv
    rw [← hv,hsum,← Nat.mul_add]
    apply Nat.mul_dvd_mul_left
    rw [show b+M*i=2*D+p*j by unfold b; omega]
    exact Nat.dvd_add hd2 (Nat.dvd_mul_right _ _)

theorem period_iff {t N : Nat} (ht : 2<t) : Period t N ↔ Divisors t N := by
  refine ⟨fun per => ?_,enough ht⟩
  intro s
  induction s using Nat.strongRecOn with
  | ind s ih =>
    intro hs hst
    apply force ht per s hs hst
    by_cases e : s=1
    · rw [e]; exact Nat.one_dvd _
    obtain ⟨p,hp,u,hu⟩ := factor s (by omega)
    have h2 := hp.1
    have hp' := Nat.le_of_dvd hs (show p ∣ s from ⟨u,hu⟩)
    have hup : 0<u := by
      by_cases he : u=0
      · rw [he,Nat.mul_zero] at hu; omega
      · omega
    have := Nat.mul_le_mul_right u h2
    have hh := ih u (by omega) hup (by omega) p hp (by omega)
    rw [hu,Nat.mul_comm]; exact hh

#print axioms period_iff
end Collision461
