import CommonBase
import OddLift
namespace Middle850
set_option maxHeartbeats 2400000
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



private def Neutral (a y k : Nat) :=
  ∀ p, Prime p → p ∣ y → a^k%p=1

private theorem reduce {a y u v : Nat} (h : Neutral a y u) (e : u ≤ v)
    {p : Nat} (hp : Prime p) (hd : p ∣ y) :
    a^v%p=a^(v-u)%p := by
  have he : a^v=a^u*a^(v-u) := by rw [← Nat.pow_add,Nat.add_sub_of_le e]
  rw [he,Nat.mul_mod,h p hp hd,Nat.one_mul,Nat.mod_mod]

private theorem smallest {a y t : Nat} (ht : 0<t) (h : Neutral a y t) :
    ∃ u, 0<u ∧ u≤t ∧ Neutral a y u ∧ ∀ v, Neutral a y v → u ∣ v := by
  have aux (k : Nat) (hk : 0<k) (h' : Neutral a y k) :
      ∃ u, 0<u ∧ u≤k ∧ Neutral a y u ∧ ∀ v, 0<v → Neutral a y v → u≤v := by
    induction k using Nat.strongRecOn with
    | ind k ih =>
      by_cases e : ∃ i, 0<i ∧ i<k ∧ Neutral a y i
      · obtain ⟨i,hi,hi',h0⟩ := e
        obtain ⟨u,hu,h1,h2,h3⟩ := ih i hi' hi h0
        exact ⟨u,hu,by omega,h2,h3⟩
      · exact ⟨k,hk,by omega,h',fun v hv hv' =>
          Nat.le_of_not_lt (fun e' => e ⟨v,hv,e',hv'⟩)⟩
  obtain ⟨u,hu,h1,h2,h3⟩ := aux t ht h
  refine ⟨u,hu,h1,h2,?_⟩
  intro v hv
  induction v using Nat.strongRecOn with
  | ind v ih =>
    by_cases e : v=0
    · rw [e]; exact Nat.dvd_zero _
    have le := h3 v (by omega) hv
    have n : Neutral a y (v-u) := fun p hp hd =>
      (reduce h2 le hp hd).symm.trans (hv p hp hd)
    have d := ih (v-u) (by omega) n
    have g := Nat.dvd_add d (Nat.dvd_refl u)
    rw [Nat.sub_add_cancel le] at g
    exact g

private theorem remove {a y u n s : Nat} (h : Neutral a y u)
    (hu : 0<u) (hs : s ≤ n) (hd : u ∣ n-s) {p : Nat} (hp : Prime p)
    (he : p ∣ y) : a^n%p=a^s%p := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases e : s=n
    · rw [e]
    have le := Nat.le_of_dvd (by omega) hd
    have dd : u ∣ n-u-s := by rw [show n-u-s=n-s-u by omega]; exact Nat.dvd_sub hd (Nat.dvd_refl _)
    exact (reduce h (by omega : u≤n) hp he).trans (ih (n-u) (by omega) (by omega) dd)


private theorem residues {x p : Nat} (hp : Prime p) :
    (p ∣ x ↔ (x+1)%p=1) ∧ (p ∣ x+2 ↔ (x+1)%p+1=p) := by
  have h0 := hp.1
  have a := Nat.mod_lt x (by omega : 0<p)
  have b := Nat.mod_lt (x+1) (by omega : 0<p)
  have c := Nat.div_add_mod x p
  have d := Nat.div_add_mod (x+1) p
  have e := Nat.div_add_mod (x+2) p
  have left : (x+1)%p=1 ↔ p ∣ x := by
    constructor
    · intro h
      exact ⟨(x+1)/p,by omega⟩
    · intro h
      rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd h,Nat.zero_add,Nat.mod_mod]
      exact Nat.mod_eq_of_lt (by omega)
  refine ⟨left.symm,?_⟩
  constructor
  · intro h
    have f := Nat.mod_eq_zero_of_dvd h
    rw [show x+2=x+1+1 by omega, Nat.add_mod (x+1) 1, Nat.mod_eq_of_lt (by omega : 1<p)] at f
    have := Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero f)
    omega
  · intro h
    exact ⟨(x+1)/p+1,by rw [Nat.mul_add,Nat.mul_one]; omega⟩



private theorem descend {u n : Nat} (hu : 0<u) (h : u<n) (hd : u ∣ 2*n) :
    ∃ s, 0<s ∧ s<n ∧ u ∣ n-s ∧ s ∣ n := by
  obtain ⟨k,hk⟩ := hd
  by_cases e : k%2=0
  · have hn : n=u*(k/2) := by
      rw [show k=2*(k/2) by omega] at hk
      grind
    have d : u ∣ n := ⟨_,hn⟩
    exact ⟨u,hu,h,Nat.dvd_sub d (Nat.dvd_refl _),d⟩
  have eq : k=2*(k/2)+1 := by omega
  have e1 : 2*n=2*(u*(k/2))+u := by
    calc
      _ = u*k := hk
      _ = u*(2*(k/2)+1) := congrArg (u * ·) eq
      _ = _ := by grind
  have e2 : u=2*(u/2) := by omega
  have e3 : n=u/2*k := by
    have hh := congrArg (· * k) e2
    grind
  exact ⟨u/2,by omega,by omega,⟨k/2,by omega⟩,⟨k,e3⟩⟩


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

private theorem oddFactor {k : Nat} (hk : 2≤k) (ho : k%2=1) :
    ∃ p r, Prime p ∧ p%2=1 ∧ r%2=1 ∧ k=p*r := by
  obtain ⟨p,hp,r,he⟩ := factor k hk
  have po : p%2=1 := by rw [he,Nat.mul_mod] at ho; by_cases e : p%2=0 <;> simp_all only [e, Nat.zero_mul, Nat.zero_mod] <;> omega
  have ro : r%2=1 := by rw [he,Nat.mul_mod] at ho; by_cases e : r%2=0 <;> simp_all only [e, Nat.mul_zero, Nat.zero_mod] <;> omega

  exact ⟨p,r,hp,po,ro,he⟩

private theorem onlyTwo {v : Nat} (hv : 2<v)
    (only : ∀ p, Prime p → p ∣ v → p=2) : 4 ∣ v := by
  obtain ⟨p,hp,hpd⟩ := factor v (by omega)
  rw [only p hp hpd] at hpd
  obtain ⟨w,hw⟩ := hpd
  obtain ⟨q,hq,hqd⟩ := factor w (by omega)
  rw [only q hq (Nat.dvd_trans hqd (show w ∣ v by rw [hw]; exact Nat.dvd_mul_left _ _))] at hqd
  obtain ⟨z,hz⟩ := hqd
  exact ⟨z,by omega⟩

private theorem nonsquare {v : Nat} (hv : v%4=2 ∨ v%4=3) (a : Nat) (h : v=a^2) : False := by
  rw [h,Nat.pow_two,Nat.mul_mod] at hv
  have : a%4=0 ∨ a%4=1 ∨ a%4=2 ∨ a%4=3 := by omega
  rcases this with e|e|e|e <;> rw [e] at hv <;> revert hv <;> decide

private theorem plusOdd {a k : Nat} (ha : 2≤a) (hk : 2≤k) (ho : k%2=1)
    (hs : Supported (a+1) (a^k+1)) : a=2 ∧ k=3 := by
  obtain ⟨p,r,hp,po,ro,he⟩ := oddFactor hk ho
  let z := a^r-1
  have hz : 1≤z ∧ z+1=a^r := by
    have hh := Nat.pow_le_pow_right (show 0<a by omega) (show 1≤r by omega)
    rw [Nat.pow_one] at hh
    unfold z; omega
  have hd : a+1 ∣ z+2 := by
    obtain ⟨c,hc⟩ := plus (a-1) (r/2) (by omega)
    rw [show a-1+1=a by omega,show 2*(r/2)+1=r by omega,← hz.2,show a-1+2=a+1 by omega] at hc
    exact ⟨_,hc⟩
  have h := plus_odd_prime (x:=z) hp po hz.1 (by
    rw [hz.2,← Nat.pow_mul,Nat.mul_comm r p,← he]
    exact fun q hq hq' => Nat.dvd_trans (hs q hq hq') hd)
  have hr : r=1 := by
    by_cases e : 2≤r
    · have hh := Nat.pow_le_pow_right (show 0<a by omega) e
      rw [Nat.pow_two] at hh
      have := Nat.mul_le_mul ha ha
      omega
    omega
  rw [hr,Nat.mul_one] at he
  rw [hr,Nat.pow_one] at hz
  omega

/-- One-sided support of plus neighbours has just one common-base exception. -/
theorem plus_class {a m n : Nat} (ha : 2≤a) (hm : 0<m) (hlt : m<n)
    (hs : Supported (a^m+1) (a^n+1)) : a=2 ∧ m=1 ∧ n=3 := by
  have lb (k : Nat) (hk : 0<k) : 2≤a^k := by
    have h := Nat.pow_le_pow_right (show 0<a by omega) (show 1≤k by omega)
    rw [Nat.pow_one] at h; omega
  have res (p k : Nat) (hp : Prime p) (hk : 0<k) : p ∣ a^k+1 ↔ a^k%p+1=p := by
    have := lb k hk
    have h := (residues (x:=a^k-1) hp).2
    rw [show a^k-1+2=a^k+1 by omega,show a^k-1+1=a^k by omega] at h
    exact h
  have aux (p : Nat) (hp : Prime p) (hd : p ∣ a^n+1) :
      a^n%p=a^m%p ∧ (a^n%p)*(a^n%p)%p=1 := by
    have h0 := hp.1
    have h1 := (res p n hp (by omega)).mp hd
    have h2 := (res p m hp hm).mp (hs p hp hd)
    refine ⟨by omega,?_⟩
    let r := a^n%p
    have hh : r*r=p*(r-1)+1 := by
      have eq : r=r-1+1 := by unfold r; omega
      have ep : p=r-1+1+1 := by unfold r; omega
      generalize r-1=z at eq ep ⊢
      grind
    change r*r%p=1
    rw [hh,Nat.mul_add_mod,Nat.mod_eq_of_lt (show 1<p by omega)]
  have h2 : Neutral a (a^n+1) (2*n) := by
    intro p hp hd
    rw [Nat.two_mul,Nat.pow_add,Nat.mul_mod]
    exact (aux p hp hd).2
  have hsum : Neutral a (a^n+1) (n+m) := by
    intro p hp hd
    rw [Nat.pow_add,Nat.mul_mod,← (aux p hp hd).1]
    exact (aux p hp hd).2
  have diff : Neutral a (a^n+1) (n-m) := by
    intro p hp hd
    have f := reduce hsum (by omega : n+m≤2*n) hp hd
    rw [show 2*n-(n+m)=n-m by omega] at f
    exact f.symm.trans (h2 p hp hd)
  obtain ⟨u,hu,hun,h0,hdiv⟩ := smallest (by omega : 0<n-m) diff
  obtain ⟨s,hs0,hs',hd,k,hk⟩ := descend hu (by omega) (hdiv _ h2)
  have hk2 : 2≤k := by
    by_cases e : k=0 ∨ k=1
    · rcases e with e|e <;> rw [e] at hk <;> simp at hk <;> omega
    omega
  have small : Supported (a^s+1) (a^n+1) := by
    intro p hp he
    apply (res p s hp hs0).mpr
    rw [← remove h0 hu (by omega) hd hp he]
    exact (res p n hp (by omega)).mp he
  have finish (h : a=2 ∧ n=3) : a=2 ∧ m=1 ∧ n=3 := by
    by_cases e : m=2
    · obtain ⟨rfl,rfl⟩ := h
      subst m
      have p3 : Prime 3 := by
        have c : ∀ i, i<4 → i ∣ 3 → i=1 ∨ i=3 := by decide
        exact ⟨by decide, fun d hd => c d (Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hd)) hd⟩
      exact absurd (hs 3 p3 (by decide)) (by decide)
    omega
  by_cases ho : k%2=1
  · rw [hk,Nat.pow_mul] at small
    obtain ⟨h3,h4⟩ := plusOdd (lb s hs0) hk2 ho small
    have ht : s=1 := by
      by_cases e : 2≤s
      · have hh := Nat.pow_le_pow_right (show 0<a by omega) e
        rw [Nat.pow_two] at hh
        have := Nat.mul_le_mul ha ha
        omega
      omega
    rw [ht,Nat.pow_one] at h3
    rw [ht,Nat.one_mul] at hk
    exact finish (by omega)
  have only (p : Nat) (hp : Prime p) (he : p ∣ a^n+1) : p=2 := by
    have f := (res p n hp (by omega)).mp he
    have g := (res p s hp hs0).mp (small p hp he)
    let r := a^s%p
    have hh : r*r=p*(r-1)+1 := by
      have eq : r=r-1+1 := by unfold r; have := hp.1; omega
      have ep : p=r-1+1+1 := by unfold r; have := hp.1; omega
      generalize r-1=z at eq ep ⊢
      grind
    have hsq : (a^s)^2%p=1 := by
      rw [Nat.pow_two,Nat.mul_mod]
      change r*r%p=1
      rw [hh,Nat.mul_add_mod,Nat.mod_eq_of_lt (show 1<p by have := hp.1; omega)]
    have ek : n=s*(2*(k/2)) := by rw [← show k=2*(k/2) by omega,hk]
    rw [ek,Nat.pow_mul,Nat.pow_mul,Nat.pow_mod,hsq,Nat.one_pow,
        Nat.mod_eq_of_lt (show 1<p by have := hp.1; omega)] at f
    omega
  have he : n=s*2*(k/2) := by rw [Nat.mul_assoc,← show k=2*(k/2) by omega,hk]
  have en : n=2*(n/2) := by rw [Nat.mul_comm s 2,Nat.mul_assoc] at he; omega
  have := lb n (by omega)
  obtain ⟨v,hv⟩ := onlyTwo (by omega) only
  exact (nonsquare (v:=a^n) (by omega) (a^(n/2))
    (by rw [← Nat.pow_mul,Nat.mul_comm (n/2),← en])).elim

private theorem minus (x k : Nat) :
    ∃ c, (x+1)^k = 1+x*(k+x*c) := by
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    obtain ⟨c,h⟩ := ih
    refine ⟨c + k + x*c, ?_⟩
    rw [Nat.pow_succ,h]
    grind


private theorem minus_exp {a k y : Nat} (ha : 2≤a) (hk : 2≤k)
    (he : y+1=a^k) (hs : Supported (a-1) y) : k=2 := by
  have noodd (p r : Nat) (hp : Prime p) (ho : p%2=1) (e : k=p*r) : False := by
    have hr : 0<r := by by_cases h : r=0; rw [h,Nat.mul_zero] at e; omega; omega
    have lb := Nat.pow_le_pow_right (show 0<a by omega) hr
    rw [Nat.pow_one] at lb
    obtain ⟨c,hc⟩ := minus (a-1) r
    rw [show a-1+1=a by omega] at hc
    have d : a-1 ∣ a^r-1 := ⟨r+(a-1)*c, by omega⟩
    apply minus_odd_prime (x:=a^r-1) (y:=y) hp ho (by omega)
    · rw [he,e,Nat.mul_comm p r,Nat.pow_mul,show a^r-1+1=a^r by omega]
    · exact fun q hq hq' => Nat.dvd_trans (hs q hq hq') d
  by_cases ho : k%2=1
  · obtain ⟨p,r,hp,po,_,e⟩ := oddFactor hk ho
    exact (noodd p r hp po e).elim
  by_cases hh : k=2
  · exact hh
  by_cases he' : k/2%2=1
  · obtain ⟨p,r,hp,po,_,e⟩ := oddFactor (k:=k/2) (by omega) he'
    exact (noodd p (r*2) hp po (by rw [← Nat.mul_assoc,← e]; omega)).elim
  have eq : k=4*(k/4) := by omega
  have h2 : 4≤a^2 := by rw [Nat.pow_two]; exact Nat.mul_le_mul ha ha
  have h4 : a^4=(a^2+1)*(a^2-1)+1 := by
    have h := show a^2=a^2-1+1 by omega
    rw [show 4=2*2 by decide,Nat.pow_mul]
    generalize a^2-1=z at h ⊢
    grind
  obtain ⟨c,hc⟩ := minus ((a^2+1)*(a^2-1)) (k/4)
  rw [eq,Nat.pow_mul,h4] at he
  have d : a^2+1 ∣ y := by
    refine ⟨(a^2-1)*(k/4+(a^2+1)*(a^2-1)*c),?_⟩
    rw [← Nat.mul_assoc]
    omega
  have only (p : Nat) (hp : Prime p) (hd : p ∣ a^2+1) : p=2 := by
    have hd' := hs p hp (Nat.dvd_trans hd d)
    have f := Nat.dvd_mul_right_of_dvd hd' (a+1)
    have e : a^2+1=(a-1)*(a+1)+2 := by
      have h := show a=a-1+1 by omega
      generalize a-1=z at h ⊢
      grind
    rw [e] at hd
    have := Nat.le_of_dvd (show 0<2 by decide) ((Nat.dvd_add_iff_right f).mpr hd)
    have := hp.1
    omega
  obtain ⟨v,hv⟩ := onlyTwo (by omega) only
  exact (nonsquare (v:=a^2) (by omega) a rfl).elim

/-- In the minus case the larger exponent must be twice the smaller. -/
theorem minus_class {a m n x y : Nat} (ha : 2≤a) (hm : 0<m) (hlt : m<n)
    (ex : x+1=a^m) (ey : y+1=a^n) (hs : Supported x y) : n=2*m := by
  have h1 : Neutral a y m := by
    intro p hp hd
    rw [← ex]
    exact (residues hp).1.mp (hs p hp hd)
  have h2 : Neutral a y n := by
    intro p hp hd
    rw [← ey]
    exact (residues hp).1.mp hd
  obtain ⟨u,hu,hun,h0,hdiv⟩ := smallest hm h1
  obtain ⟨k,hk⟩ := hdiv _ h2
  have hk2 : 2≤k := by
    by_cases e : k=0 ∨ k=1
    · rcases e with e|e <;> rw [e] at hk <;> simp at hk <;> omega
    omega
  have lb := Nat.pow_le_pow_right (show 0<a by omega) hu
  rw [Nat.pow_one] at lb
  have h := minus_exp (a:=a^u) (y:=y) (by omega) hk2
    (by rw [ey,← Nat.pow_mul,← hk]) (by
      intro p hp hd
      apply (residues hp).1.mpr
      rw [show a^u-1+1=a^u by omega]
      exact h0 p hp hd)
  rw [h] at hk
  by_cases e : u=m
  · omega
  have := Nat.le_of_dvd (show 0<m-u by omega) (Nat.dvd_sub (hdiv _ h1) (Nat.dvd_refl u))
  omega

/-- Even one-way support inclusions suffice to exclude a common base
for the two entries in any of the three corresponding positions. -/
theorem three_positions {x y a m n : Nat} (hx : 1≤x)
    (ha : 2≤a) (hm : 0<m) (hlt : m<n)
    (h0 : Supported x y) (h1 : Supported (x+1) (y+1)) (h2 : Supported (x+2) (y+2)) :
    ¬(x=a^m ∧ y=a^n) ∧ ¬(x+1=a^m ∧ y+1=a^n) ∧ ¬(x+2=a^m ∧ y+2=a^n) := by
  refine ⟨?_,fun h => no_common_base ha hm hlt h.1 h.2 h0 h2,?_⟩
  · rintro ⟨rfl,rfl⟩
    obtain ⟨rfl,rfl,rfl⟩ := plus_class ha hm hlt h1
    have p5 : Prime 5 := by
      have c : ∀ i, i<6 → i ∣ 5 → i=1 ∨ i=5 := by decide
      exact ⟨by decide,fun d hd => c d (Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hd)) hd⟩
    exact absurd (h2 5 p5 (by decide)) (by decide)
  · rintro ⟨ex,ey⟩
    have eq := minus_class ha hm hlt ex ey h1
    rw [eq,Nat.mul_comm 2 m,Nat.pow_mul,← ex] at ey
    have hh : y=x*(x+4)+2 := by grind
    have only (p : Nat) (hp : Prime p) (hd : p ∣ y) : p=2 := by
      have f := Nat.dvd_mul_right_of_dvd (h0 p hp hd) (x+4)
      rw [hh] at hd
      have := Nat.le_of_dvd (show 0<2 by decide) ((Nat.dvd_add_iff_right f).mpr hd)
      have := hp.1
      omega
    have hy : 2<y := by have := Nat.mul_pos hx (show 0<x+4 by omega); omega
    obtain ⟨v,hv⟩ := onlyTwo hy only
    exact nonsquare (by omega) (x+2) ey

#print axioms plus_class
#print axioms minus_class
#print axioms three_positions
end Middle850
