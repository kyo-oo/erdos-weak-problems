import Collision
namespace Collision461
set_option maxHeartbeats 1800000

/-- Position k repeats an earlier smooth component in this window. -/
def Repeat (t x k : Nat) := ∃ i, i<k ∧ Match t (x+i) (x+k)

/-- Distinct components counted once at their first position. -/
noncomputable def tally (t x : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => by
    classical
    exact tally t x k + if Repeat t x k then 0 else 1

def CountPeriod (t N : Nat) := ∀ x, 0<x → tally t x t = tally t (x+N) t

theorem count_of_pattern {t N : Nat} (per : Period t N) : CountPeriod t N := by
  intro x hx
  have h (k : Nat) (hk : k≤t) : tally t x k = tally t (x+N) k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have he : Repeat t x k ↔ Repeat t (x+N) k := by
        unfold Repeat
        apply exists_congr
        intro i
        apply and_congr_right
        intro hi
        rw [show x+N+i=x+i+N by omega, show x+N+k=x+k+N by omega]
        exact per _ _ (by omega) (by omega) (by omega)
      rw [tally,tally,ih (by omega)]
      split <;> split
      · rfl
      · exact absurd (he.mp (by assumption)) (by assumption)
      · exact absurd (he.mpr (by assumption)) (by assumption)
      · rfl
  exact h t (by omega)

private theorem compare {t x y k : Nat}
    (sub : ∀ j, j<k → Repeat t y j → Repeat t x j) :
    tally t x k ≤ tally t y k ∧ (tally t x k = tally t y k →
      ∀ j, j<k → Repeat t x j → Repeat t y j) := by
  induction k with
  | zero => exact ⟨Nat.le_refl _,by intro h j hj; omega⟩
  | succ k ih =>
    obtain ⟨hle,hf⟩ := ih (fun j hj => sub j (by omega))
    have e := sub k (by omega)
    rw [tally,tally]
    split <;> split
    · exact ⟨by omega,fun he i hi hi' => by
        by_cases g : i=k
        · subst i; assumption
        exact hf (by omega) i (by omega) hi'⟩
    · exact ⟨by omega,by intro h; omega⟩
    · exact absurd (e (by assumption)) (by assumption)
    · exact ⟨by omega,fun he i hi hi' => hf (by omega) i (by
        by_cases g : i=k
        · subst i; contradiction
        omega) hi'⟩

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



private theorem identify {t h x i d u : Nat} (hc : Common h (x+h))
    (hd : 0<d) (hle : d≤h) (hh : 2*h<t) (hi : i≤2*h)
    (he : x+i=d*u) (ru : Rough t u) : i=h ∨ i+d=h ∨ i=h+d := by
  have ds := hc d hd hle
  have dx : d ∣ x+i := ⟨_,he⟩
  have aux (s : Nat) (hs : 0<s) (hs' : s≤h) (dd : d ∣ s) (dv : s ∣ x+i) : s=d := by
    rw [he] at dv
    exact Nat.dvd_antisymm ((rough_coprime ru s hs (by omega)).dvd_of_dvd_mul_right dv) dd
  by_cases l : i<h
  · have h1 : d ∣ h-i := by rw [show h-i=x+h-(x+i) by omega]; exact Nat.dvd_sub ds dx
    have h2 := hc (h-i) (by omega) (by omega)
    have h3 := Nat.dvd_sub h2 (Nat.dvd_refl (h-i))
    rw [show x+h-(h-i)=x+i by omega] at h3
    have := aux (h-i) (by omega) (by omega) h1 h3
    omega
  by_cases r : h<i
  · have h1 : d ∣ i-h := by rw [show i-h=x+i-(x+h) by omega]; exact Nat.dvd_sub dx ds
    have h2 := hc (i-h) (by omega) (by omega)
    have h3 := Nat.dvd_add h2 (Nat.dvd_refl (i-h))
    rw [show x+h+(i-h)=x+i by omega] at h3
    have := aux (i-h) (by omega) (by omega) h1 h3
    omega
  omega

private theorem symmetric {t h x i j : Nat} (hc : Common h (x+h))
    (ht : 2<t) (hh : 2*h<t) (hi : i<j) (hj : j≤2*h)
    (hm : Match t (x+i) (x+j)) : i+j=2*h := by
  obtain ⟨d,u,v,hd,hu,hv,ru,rv⟩ := hm
  have := small ht ru rv (by omega : d*u<d*v)
  have := identify hc hd (by omega) hh (by omega : i≤2*h) hu ru
  have := identify hc hd (by omega) hh hj hv rv
  omega

private theorem center (t h : Nat) (ht : 2<t) (hh : 2*h<t) :
    ∃ x, 0<x ∧ Divisors t (x+h) ∧ Common t (x+h) ∧ ∀ s, 0<s → s≤h →
      Match t (x+(h-s)) (x+(h+s)) := by
  obtain ⟨D,hD,c⟩ := commonExists t
  have h1 := Nat.le_of_dvd hD (c t (by omega) (by omega))
  have h2 := Nat.mul_le_mul_left D (show 1≤D by omega)
  let x := D*D-h
  have e : x+h=D*D := by unfold x; omega
  refine ⟨x,by unfold x; omega,?_,?_,?_⟩
  · intro s hs hs' p hp hl
    rw [e]; exact Nat.mul_dvd_mul (c s hs (by omega)) (c p (by have := hp.1; omega) (by omega))
  · intro s hs hs'
    rw [e]; exact Nat.dvd_mul_right_of_dvd (c s hs (by omega)) D
  intro s hs hs'
  obtain ⟨z,hz⟩ := c s hs (by omega)
  let m := z*D
  have em : x+h=s*m := by unfold m; rw [e,← Nat.mul_assoc,← hz]
  have hm : 0<m := by by_cases a : m=0; rw [a,Nat.mul_zero] at em; omega; omega
  have base (p : Nat) (hp : Prime p) (hl : p<t) : p ∣ m :=
    Nat.dvd_mul_left_of_dvd (c p (by have := hp.1;omega) (by omega)) _
  refine ⟨s,m-1,m+1,hs,?_,?_,?_,?_⟩
  · rw [Nat.mul_sub_left_distrib,Nat.mul_one]; omega
  · rw [Nat.mul_add,Nat.mul_one]; omega
  · intro p hp hl d
    have h := Nat.dvd_sub (base p hp hl) d
    rw [show m-(m-1)=1 by omega] at h
    have := Nat.dvd_one.mp h
    have := hp.1; omega
  · intro p hp hl d
    have := Nat.dvd_one.mp ((Nat.dvd_add_iff_right (base p hp hl)).mpr d)
    have := hp.1; omega

private theorem count_iter {t N : Nat} (per : CountPeriod t N) (r : Nat) :
    CountPeriod t (r*N) := by
  intro x hx
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Nat.succ_mul,← Nat.add_assoc,ih]
    exact per _ (by omega)


-- At an even length the rightmost position is outside the paired
-- part of the window. It can compensate for at most one lost pair.
private theorem twice {t x y k i j : Nat}
    (sub : ∀ l, l<k → Repeat t y l → Repeat t x l) (hi : i<j) (hj : j<k)
    (a : Repeat t x i) (b : ¬ Repeat t y i)
    (c : Repeat t x j) (d : ¬ Repeat t y j) :
    tally t x k+2 ≤ tally t y k := by
  induction k with
  | zero => omega
  | succ k ih =>
    have sub' := fun l (hl : l<k) => sub l (by omega)
    by_cases e : k=j
    · subst k
      obtain ⟨hle,hf⟩ := compare sub'
      have hne : tally t x j ≠ tally t y j := fun h => b (hf h i hi a)
      rw [tally,tally]
      split <;> first | contradiction | omega
    have := ih sub' (by omega)
    have f := sub k (by omega)
    rw [tally,tally]
    split <;> split <;> first | omega | exact absurd (f (by assumption)) (by assumption)

private theorem half_edge {t h y s : Nat} (eq : t=2*h+2)
    (hs : h+1=2*s) (cm : Common h (y+h)) (hd : s*3 ∣ y+h) :
    ¬ Repeat t y (2*h+1) := by
  rintro ⟨i,hi,d,u,v,h0,hu,hv,ru,rv⟩
  have h1 := small (by omega : 2<t) ru rv (by omega : d*u<d*v)
  have h2 := identify cm h0 (by omega) (by omega) (by omega : i≤2*h) hu ru
  have hs' : 0<s := by omega
  have hdv : s ∣ d*v := by
    rw [← hv,show y+(2*h+1)=y+h+s*2 by omega]
    exact Nat.dvd_add (Nat.dvd_trans (Nat.dvd_mul_right _ _) hd) (Nat.dvd_mul_right _ _)
  have ds := (rough_coprime rv s hs' (by omega)).dvd_of_dvd_mul_right hdv
  have es : d=s := Nat.eq_of_dvd_of_lt_two_mul (by omega) ds (by omega)
  have ei : i=h := by
    by_cases e : i=h
    · exact e
    have h3 : i+s=h := by omega
    have hvu : v=u+3 := by
      apply Nat.eq_of_mul_eq_mul_left h0
      rw [Nat.mul_add]
      omega
    have := ru 2 two (by omega)
    have := rv 2 two (by omega)
    omega
  have dp : s*3 ∣ s*u := by rw [← es,← hu,ei,es]; exact hd
  have p3 : Prime 3 := by
    have c : ∀ i, i<4 → i ∣ 3 → i=1 ∨ i=3 := by decide
    exact ⟨by decide, fun d dd => c d (Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) dd)) dd⟩
  exact ru 3 p3 (by omega) (Nat.dvd_of_mul_dvd_mul_left hs' dp)

private theorem even_center {t h x y : Nat} (eq : t=2*h+2) (ht : 2<t)
    (base : ∀ s, 0<s → s≤h → Match t (x+(h-s)) (x+(h+s)))
    (cy : Common h (y+h)) (same : tally t x t=tally t y t)
    (half : ∀ s, h+1=2*s → (y+h)%(h+1)=s → s*3 ∣ y+h) : h+1 ∣ y+h := by
  let r := (y+h)%(h+1)
  let l := h+1-r
  have hr : r<h+1 := Nat.mod_lt _ (by omega)
  by_cases g : r=0
  · exact Nat.dvd_of_mod_eq_zero g
  have hl : 0<l ∧ l≤h := by unfold l; omega
  have sub (j : Nat) (hj : j<2*h+1) (u : Repeat t y j) : Repeat t x j := by
    obtain ⟨i,hi,m⟩ := u
    have := symmetric cy ht (by omega) hi (by omega) m
    refine ⟨i,hi,?_⟩
    have f := base (j-h) (by omega) (by omega)
    rw [show h-(j-h)=i by omega,show h+(j-h)=j by omega] at f
    exact f
  have miss (s : Nat) (hs : 0<s) (hs' : s≤h)
      (e : h+1 ∣ y+(h-s) ∨ h+1 ∣ y+(h+s)) : ¬ Repeat t y (h+s) := by
    rintro ⟨i,hi,m⟩
    have a := symmetric cy ht (by omega) hi (by omega) m
    obtain ⟨d,u,v,hd,hu,hv,ru,rv⟩ := m
    have h1 := small ht ru rv (by omega : d*u<d*v)
    have kill (z : Nat) (rz : Rough t z) (dz : h+1 ∣ d*z) : False := by
      have := Nat.le_of_dvd hd ((rough_coprime rz (h+1) (by omega) (by omega)).dvd_of_dvd_mul_right dz)
      omega
    rcases e with e|e
    · rw [show h-s=i by omega,hu] at e
      exact kill u ru e
    · rw [hv] at e; exact kill v rv e
  have f : y+h=(h+1)*((y+h)/(h+1))+r := (Nat.div_add_mod _ _).symm
  have a : Repeat t x (h+r) := ⟨h-r,by omega,base r (by omega) (by omega)⟩
  have b := miss r (by omega) (by omega) (.inl ⟨(y+h)/(h+1),by omega⟩)
  have c : Repeat t x (h+l) := ⟨h-l,by omega,base l hl.1 hl.2⟩
  have d := miss l hl.1 hl.2 (.inr ⟨(y+h)/(h+1)+1,by rw [Nat.mul_add,Nat.mul_one]; unfold l; omega⟩)
  have endEq : tally t x (2*h+1+1)=tally t y (2*h+1+1) := by
    rw [show 2*h+1+1=t by omega]; exact same
  conv at endEq => lhs; rw [tally]
  conv at endEq => rhs; rw [tally]
  by_cases e : r=l
  · have s2 : h+1=2*r := by unfold l at e; omega
    have edge := half_edge eq s2 cy (half r s2 rfl)
    obtain ⟨le,imp⟩ := compare sub
    have ne : tally t x (2*h+1) ≠ tally t y (2*h+1) :=
      fun z => b (imp z (h+r) (by omega) a)
    split at endEq <;> (try split at endEq) <;> first | contradiction | omega
  have h2 : tally t x (2*h+1)+2 ≤ tally t y (2*h+1) := by
    by_cases g' : r<l
    · exact twice sub (by omega : h+r<h+l) (by omega) a b c d
    · exact twice sub (by omega : h+l<h+r) (by omega) c d a b
  split at endEq <;> split at endEq <;> omega


private theorem edgeFree {t h x N : Nat} (ht : 2<t)
    (eq : t=2*h+2) (hx : 0<x) (dc : Divisors t (x+h))
    (c : Common t (x+h))
    (base : ∀ s, 0<s → s≤h → Match t (x+(h-s)) (x+(h+s)))
    (per : CountPeriod t N) (cm : Common h N) :
    ¬ Repeat t (x+N) (2*h+1) := by
  have d0 := c (h+1) (by omega) (by omega)
  have cy : Common h (x+N+h) := by
    intro d hd hl
    rw [show x+N+h=x+h+N by omega]
    exact Nat.dvd_add (c d hd (by omega)) (cm d hd hl)
  have d : h+1 ∣ x+N+h := by
    by_cases e : h+1=2*((x+N+h)%(h+1))
    · have c3 : Common h (x+3*N+h) := by
        intro d hd hl
        rw [show x+3*N+h=x+h+3*N by omega]
        exact Nat.dvd_add (c d hd (by omega)) (Nat.dvd_mul_left_of_dvd (cm d hd hl) _)
      have d3 := even_center eq ht base c3 (count_iter per 3 x hx) (by
        intro s he _
        have p3 : Prime 3 := by
          have check : ∀ i, i<4 → i ∣ 3 → i=1 ∨ i=3 := by decide
          exact ⟨by decide, fun b db => check b (Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) db)) db⟩
        rw [show x+3*N+h=x+h+3*N by omega]
        exact Nat.dvd_add (dc s (by omega) (by omega) 3 p3 (by omega))
          (by rw [Nat.mul_comm s 3]; exact Nat.mul_dvd_mul_left _ (cm s (by omega) (by omega))))
      have d2 : h+1 ∣ 2*(x+N+h) := by
        have f := Nat.div_add_mod (x+N+h) (h+1)
        exact ⟨(x+N+h)/(h+1)*2+1,by rw [Nat.mul_add (h+1),← Nat.mul_assoc,Nat.mul_one]; omega⟩
      have d4 := Nat.dvd_add d3 (Nat.dvd_mul_left_of_dvd d0 2)
      have d5 := Nat.dvd_sub d4 d2
      rw [show x+3*N+h+2*(x+h)-2*(x+N+h)=x+N+h by omega] at d5
      exact d5
    · exact even_center eq ht base cy (per x hx) (fun s hs he => by omega)
  rintro ⟨i,hi,d',u,v,h0,hu,hv,ru,rv⟩
  have h1 := small ht ru rv (by omega : d'*u<d'*v)
  have f := Nat.dvd_add d (Nat.dvd_refl (h+1))
  rw [show x+N+h+(h+1)=x+N+(2*h+1) by omega,hv] at f
  have := Nat.le_of_dvd h0 ((rough_coprime rv (h+1) (by omega) (by omega)).dvd_of_dvd_mul_right f)
  omega

private theorem mirror {t h x N : Nat} (ht : 2<t) (eq : t=2*h+1 ∨ t=2*h+2)
    (hx : 0<x) (dc : Divisors t (x+h)) (c : Common t (x+h))
    (base : ∀ s, 0<s → s≤h → Match t (x+(h-s)) (x+(h+s)))
    (per : CountPeriod t N) (cm : Common h N) (s : Nat) (hs : 0<s) (hs' : s≤h) :
    Match t (x+N+(h-s)) (x+N+(h+s)) := by
  have cc : Common h (x+N+h) := by
    intro d hd hl
    rw [show x+N+h=x+h+N by omega]
    exact Nat.dvd_add (c d hd (by omega)) (cm d hd hl)
  have sub (j : Nat) (hj : j<t) (r : Repeat t (x+N) j) : Repeat t x j := by
    have bound : j≤2*h := by
      by_cases he : j=2*h+1
      · subst j
        exact (edgeFree ht (by omega) hx dc c base per cm r).elim
      omega
    obtain ⟨i,hi,m⟩ := r
    have := symmetric cc ht (by omega) hi (by omega) m
    refine ⟨i,hi,?_⟩
    have f := base (j-h) (by omega) (by omega)
    rw [show h-(j-h)=i by omega,show h+(j-h)=j by omega] at f
    exact f
  obtain ⟨i,hi,m⟩ := (compare sub).2 (per x hx) (h+s) (by omega)
    ⟨h-s,by omega,base s hs hs'⟩
  have := symmetric cc ht (by omega) hi (by omega) m
  rw [show h-s=i by omega]
  exact m

private theorem count_force {t N h : Nat} (ht : 2<t) (eq : t=2*h+1 ∨ t=2*h+2)
    (per : CountPeriod t N) (cm : Common h N) : Divisors t N := by
  intro s hs hst p hp hpt
  have hs' : s≤h := by omega
  obtain ⟨M,hM⟩ := cm s hs hs'
  by_cases e : p ∣ M
  · rw [hM]; exact Nat.mul_dvd_mul_left s e
  exfalso
  have co := cop hp e
  obtain ⟨i,j,he⟩ := signed M p
  rw [co.symm.gcd_eq_one] at he
  obtain ⟨x,hx,dc,c,base⟩ := center t h ht (by omega)
  have ci : Common h (i*N) := fun d hd hl => Nat.dvd_mul_left_of_dvd (cm d hd hl) i
  obtain ⟨d,u,v,hd,hu,hv,ru,rv⟩ := mirror ht eq hx dc c base (count_iter per i) ci s hs hs'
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

  have dd := Nat.dvd_add (dc s hs hst p hp hpt) (Nat.dvd_mul_right (s*p) j)
  rw [Nat.mul_assoc s p j] at dd
  rcases he with he|he
  · apply kill u ru
    rw [he,Nat.mul_add,Nat.mul_one] at hsum
    rw [← hu,show x+i*N+(h-s)=x+h+s*(p*j) by omega]
    exact dd
  · apply kill v rv
    rw [he,Nat.mul_add,Nat.mul_one] at dd
    rw [← hv,show x+i*N+(h+s)=x+h+(s*(M*i)+s) by omega]
    exact dd

private theorem descendCount {t N h : Nat} (ht : 2<t) (eq : t=2*h+1 ∨ t=2*h+2)
    (per : CountPeriod t N) (r : Nat) (hr : 0<r) (hc : Common h (r*N)) :
    Divisors t N := by
  induction r using Nat.strongRecOn with
  | ind r ih =>
    have dv := count_force ht eq (count_iter per r) hc
    by_cases e : r=1
    · rw [e,Nat.one_mul] at dv; exact dv
    obtain ⟨p,hp,k,hk⟩ := factor r (by omega)
    have h0 := hp.1
    have hk' : 0<k := by
      by_cases g : k=0
      · rw [g,Nat.mul_zero] at hk; omega
      omega
    have := Nat.mul_le_mul_right k h0
    apply ih k (by omega) hk'
    intro s hs hs'
    by_cases hl : p<t
    · have d := dv s hs (by omega) p hp hl
      rw [hk,Nat.mul_assoc,Nat.mul_comm s p] at d
      exact Nat.dvd_of_mul_dvd_mul_left (by omega) d
    · have co := cop hp (show ¬ p ∣ s by intro g; have := Nat.le_of_dvd hs g; omega)
      have d := hc s hs hs'
      rw [hk,Nat.mul_assoc] at d
      exact co.symm.dvd_of_dvd_mul_left d


/-- A shift preserving the number of distinct smooth components
for every start must preserve the entire equality pattern. -/
theorem count_iff {t N : Nat} (ht : 2<t) :
    CountPeriod t N ↔ Divisors t N := by
  refine ⟨fun per => ?_,fun hd => count_of_pattern ((period_iff ht).mpr hd)⟩
  obtain ⟨D,hD,c⟩ := commonExists ((t-1)/2)
  exact descendCount ht (h:=(t-1)/2) (by omega) per D hD
    (fun d hd hl => Nat.dvd_mul_right_of_dvd (c d hd hl) N)

theorem count_pattern {t N : Nat} (ht : 2<t) : CountPeriod t N ↔ Period t N :=
  (count_iff ht).trans (period_iff ht).symm

#print axioms count_of_pattern
#print axioms count_iff
#print axioms count_pattern
end Collision461
