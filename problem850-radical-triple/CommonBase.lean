import Middle
namespace Middle850
set_option maxHeartbeats 1600000

-- Exponents that are neutral for both endpoint supports.
private def Neutral (a y k : Nat) :=
  ∀ p, Prime p → (p ∣ y ∨ p ∣ y+2) → a^k%p=1

private theorem reduce {a y u v : Nat} (h : Neutral a y u) (e : u ≤ v)
    {p : Nat} (hp : Prime p) (hd : p ∣ y ∨ p ∣ y+2) :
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
    (he : p ∣ y ∨ p ∣ y+2) : a^n%p=a^s%p := by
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

private theorem init {x y a m n : Nat} (hm : x+1=a^m) (hn : y+1=a^n)
    (hl : Supported x y) (hr : Supported (x+2) (y+2)) :
    Neutral a y (2*n) ∧ Neutral a y (n+m) := by
  have aux (p : Nat) (hp : Prime p) (hd : p ∣ y ∨ p ∣ y+2) :
      a^n%p=a^m%p ∧ (a^n%p)*(a^n%p)%p=1 := by
    have h0 := hp.1
    rw [← hm,← hn]
    rcases hd with hd|hd
    · rw [(residues hp).1.mp hd,(residues hp).1.mp (hl p hp hd),Nat.one_mul]
      exact ⟨rfl,Nat.mod_eq_of_lt (by omega)⟩
    · have h1 := (residues hp).2.mp hd
      have h2 := (residues hp).2.mp (hr p hp hd)
      refine ⟨by omega,?_⟩
      let r := (y+1)%p
      have hh : r*r=p*(r-1)+1 := by
        have eq : r=r-1+1 := by unfold r; omega
        have ep : p=r-1+1+1 := by unfold r; omega
        generalize r-1=z at eq ep ⊢
        grind
      change r*r%p=1
      rw [hh,Nat.mul_add_mod,Nat.mod_eq_of_lt (show 1<p by omega)]
  constructor
  · intro p hp hd
    rw [Nat.two_mul,Nat.pow_add,Nat.mul_mod]
    exact (aux p hp hd).2
  · intro p hp hd
    rw [Nat.pow_add,Nat.mul_mod,← (aux p hp hd).1]
    exact (aux p hp hd).2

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

/-- No common-base pair of middle terms works. Only the inclusions
from the larger endpoints to the smaller endpoints are needed. -/
theorem no_common_base {x y a m n : Nat} (ha : 2≤a) (hm : 0<m) (hlt : m<n)
    (ex : x+1=a^m) (ey : y+1=a^n) (hl : Supported x y)
    (hr : Supported (x+2) (y+2)) : False := by
  obtain ⟨h2,hs⟩ := init ex ey hl hr
  have diff : Neutral a y (n-m) := by
    intro p hp hd
    have f := reduce hs (by omega : n+m≤2*n) hp hd
    rw [show 2*n-(n+m)=n-m by omega] at f
    exact f.symm.trans (h2 p hp hd)
  obtain ⟨u,hu,hun,h0,hdiv⟩ := smallest (by omega : 0<n-m) diff
  obtain ⟨s,hs0,hs',hd,k,hk⟩ := descend hu (by omega) (hdiv _ h2)
  have hk2 : 2≤k := by
    by_cases e : k=0 ∨ k=1
    · rcases e with e|e <;> rw [e] at hk <;> simp at hk <;> omega
    omega
  let z := a^s-1
  have hz : 1≤z ∧ z+1=a^s := by
    have hh := Nat.pow_le_pow_right (show 0<a by omega) (show 1≤s by omega)
    rw [Nat.pow_one] at hh
    unfold z; omega
  have tr (p : Nat) (hp : Prime p) (hd' : p ∣ y ∨ p ∣ y+2) :
      (y+1)%p=(z+1)%p := by
    rw [ey,hz.2]
    exact remove h0 hu (by omega) hd hp hd'
  apply no_middle_power (x:=z) (y:=y) hz.1 hk2
  · rw [ey,hz.2,← Nat.pow_mul,← hk]
  · intro p hp he
    apply (residues hp).1.mpr
    rw [← tr p hp (.inl he)]
    exact (residues hp).1.mp he
  · intro p hp he
    apply (residues hp).2.mpr
    rw [← tr p hp (.inr he)]
    exact (residues hp).2.mp he

#print axioms no_common_base
end Middle850
