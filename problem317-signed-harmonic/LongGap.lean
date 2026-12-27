import Switch
import ReturnPair
namespace LongGap317
open Switch317
set_option maxHeartbeats 2000000

private theorem modulus (W : Nat) :
    ∃ m, m%2=1 ∧ ∀ d, d ≤ W → d%2=1 → d*d ∣ m := by
  induction W with
  | zero => exact ⟨1,rfl,fun d hd ho => by omega⟩
  | succ W ih =>
    obtain ⟨m,hm,h⟩ := ih
    by_cases e : (W+1)%2=1
    · refine ⟨m*((W+1)*(W+1)),?_,?_⟩
      · rw [Nat.mul_mod,hm,Nat.mul_mod (W+1),e] <;> decide
      · intro d hd ho
        by_cases he : d=W+1
        · subst d; exact Nat.dvd_mul_left _ _
        · exact Nat.dvd_mul_right_of_dvd (h d (by omega) ho) _
    · exact ⟨m,hm,fun d hd ho => h d (by omega) ho⟩

private theorem covered {r d L : Nat} (hd : 1<d) (hr : d<r) (ho : d%2=1)
    (he : ∃ z, 4*r=d*d*z+d ∨ 4*r+d=d*d*z)
    (h : Common (r-1) L) : r ∣ L := by
  obtain ⟨z,hz⟩ := he
  have hc : Nat.Coprime 2 d := by
    rw [Nat.coprime_iff_gcd_eq_one,Nat.gcd_rec,ho]; decide
  have hc4 : Nat.Coprime d 4 := hc.symm.mul_right hc.symm
  have hh : d ∣ d*d*z := Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_right d d) z
  have hdiv : d ∣ 4*r := by
    rcases hz with hz|hz
    · rw [hz]; exact Nat.dvd_add hh (Nat.dvd_refl _)
    · exact (Nat.dvd_add_iff_left (Nat.dvd_refl d)).mpr (by rw [hz]; exact hh)
  obtain ⟨v,hv⟩ := hc4.dvd_of_dvd_mul_left hdiv
  have hdv : 0<v := by
    by_cases e : v=0
    · rw [e,Nat.mul_zero] at hv; omega
    · omega
  have hvr : v < r := by have := Nat.mul_le_mul_right v hd; omega
  have hcop : Nat.Coprime d v := by
    let g := Nat.gcd d v
    have g1 : g ∣ 4*v := Nat.dvd_mul_left_of_dvd (Nat.gcd_dvd_right _ _) _
    have g2 : g ∣ d*z := Nat.dvd_mul_right_of_dvd (Nat.gcd_dvd_left _ _) _
    apply Nat.dvd_one.mp
    rcases hz with hz|hz
    · have eq : 4*v=d*z+1 := by
        apply Nat.eq_of_mul_eq_mul_left (by omega : 0<d)
        grind
      rw [eq] at g1
      exact (Nat.dvd_add_iff_right g2).mpr g1
    · have eq : 4*v+1=d*z := by
        apply Nat.eq_of_mul_eq_mul_left (by omega : 0<d)
        grind
      rw [← eq] at g2
      exact (Nat.dvd_add_iff_right g1).mpr g2
  rw [hv]
  exact hcop.mul_dvd_of_dvd_of_dvd (h d (by omega) (by omega)) (h v hdv (by omega))

private theorem extend {n K L : Nat} (h : Least n L) (hn : n≤K)
    (add : ∀ i, n<i → i≤K → Common (i-1) L → i ∣ L) : Least K L := by
  have aux (i : Nat) (hi : i≤K) : Common i L := by
    induction i with
    | zero => intro j hj hj'; omega
    | succ i ih =>
      intro j hj hj'
      by_cases e : j≤n
      · exact h.2.1 j hj e
      by_cases e' : j=i+1
      · apply add j (by omega) (by omega)
        rw [e']; exact ih (by omega)
      exact ih (by omega) j hj (by omega)
  exact ⟨h.1,aux K (by omega),fun D hD => h.2.2 D (fun j hj h' => hD j hj (by omega))⟩

private theorem leftExtend {n q W L M : Nat} (h : Least n L) (hn : n<q)
    (hw : q ≤ n+W) (hq : 10*W+10<q) (hd : M ∣ 4*q-1)
    (hm : ∀ d, d ≤ 4*W+1 → d%2=1 → d*d ∣ M) : Least (q-1) L := by
  apply extend h (by omega)
  intro i hi hq' c
  let d := 4*(q-i)-1
  have ht : 1<d ∧ d<i ∧ d≤4*W+1 ∧ d%2=1 := by unfold d; omega
  obtain ⟨z,hz⟩ := Nat.dvd_trans (hm d ht.2.2.1 ht.2.2.2) hd
  exact covered ht.1 ht.2.1 ht.2.2.2 ⟨z,.inr (by unfold d at *; omega)⟩ c

private theorem rightShrink {n q W L M : Nat} (h : Least n L) (hn : q≤n)
    (hw : n≤q+W) (hq : 10*W+10<q) (hd : M ∣ 4*q-1)
    (hm : ∀ d, d ≤ 4*W+1 → d%2=1 → d*d ∣ M) : Least q L := by
  refine ⟨h.1,fun j hj hj' => h.2.1 j hj (by omega),?_⟩
  intro D hD
  apply h.2.2
  have aux (i : Nat) (hi : i≤n) : Common i D := by
    induction i with
    | zero => intro j hj hj'; omega
    | succ i ih =>
      intro j hj hj'
      by_cases e : j≤q
      · exact hD j hj e
      by_cases e' : j≤i
      · exact ih (by omega) j hj e'
      let d := 4*(j-q)+1
      have ht : 1<d ∧ d<j ∧ d≤4*W+1 ∧ d%2=1 := by unfold d; omega
      obtain ⟨z,hz⟩ := Nat.dvd_trans (hm d ht.2.2.1 ht.2.2.2) hd
      refine covered ht.1 ht.2.1 ht.2.2.2 ⟨z,.inl (by unfold d at *; omega)⟩ ?_
      rw [show j-1=i by omega]
      exact ih (by omega)
  exact aux n (by omega)


private theorem cop {p k : Nat} (hp : Prime p) (hk : ¬ p ∣ k) : p.Coprime k := by
  rcases hp.2 _ (Nat.gcd_dvd_left p k) with h|h
  · exact h
  · exact (hk (h ▸ Nat.gcd_dvd_right p k)).elim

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

private theorem isolate {p L n t m : Nat} (hp : Prime p) (hb : t=p^m) (h : n < 2*t)
    (hc : Common n L) (hd : t ∣ L) (a : Nat → Bool) :
    ∃ x, sub L a n = p*x ∨ sub L a n = p*x + L/t := by
  have hh (k : Nat) (hk : k ≤ n) :
      ∃ x, sub L a k = p*x + (if t ≤ k ∧ a t then L/t else 0) := by
    have h0 := hp.1
    have ht : 0<t := by rw [hb]; exact Nat.pow_pos (by omega)
    induction k with
    | zero => exact ⟨0, by simp [sub, show ¬ t ≤ 0 by omega]⟩
    | succ k ih =>
      obtain ⟨x,hx⟩ := ih (by omega)
      rw [sub,hx]
      by_cases e : k+1 = t
      · clear hb; subst t
        exact ⟨x, by simp [show ¬ k+1 ≤ k by omega]⟩
      have hne : ¬ t ∣ k+1 := fun d => e (Nat.eq_of_dvd_of_lt_two_mul (by omega) d (by omega))
      have hdiv := Nat.mul_div_cancel' (hc (k+1) (by omega) hk)
      have hv : p ∣ L/(k+1) := by
        apply Classical.byContradiction
        intro hnot
        have hco : Nat.Coprime t (L/(k+1)) := by rw [hb]; exact (cop hp hnot).pow_left m
        exact hne (hco.dvd_of_dvd_mul_right (by rw [hdiv]; exact hd))
      obtain ⟨z,hz⟩ := hv
      simp only [show (t ≤ k+1) ↔ (t ≤ k) by omega, hz]
      cases a (k+1) with
      | false => exact ⟨x, by simp⟩
      | true => exact ⟨x+z, by simp only [if_true, Nat.mul_add]; omega⟩
  obtain ⟨x,hx⟩ := hh n (by omega)
  refine ⟨x, ?_⟩
  split at hx <;> omega

private theorem unit {p L n t m : Nat} (hp : Prime p) (hb : t=p^m) (h : n < 2*t)
    (hc : Common n L) (hd : t ∣ L) (a b : Nat → Bool)
    (e : sub L a n = sub L b n + 1) : L/t % p = 1 ∨ L/t % p + 1 = p := by
  obtain ⟨x,hx⟩ := isolate hp hb h hc hd a
  obtain ⟨y,hy⟩ := isolate hp hb h hc hd b
  have h0 := hp.1
  have aux : (sub L a n) % p = (sub L b n + 1) % p := by rw [e]
  rcases hx with hx|hx <;> rcases hy with hy|hy <;>
    rw [hx,hy] at aux <;>
    simp only [Nat.add_assoc, Nat.mul_add_mod, Nat.mul_mod_right, Nat.mod_eq_of_lt (show 1 < p by omega)] at aux
  · omega
  · have h1 := Nat.mod_lt (L/t) (by omega : p > 0)
    rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < p by omega)] at aux
    have h2 := Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero aux.symm)
    omega
  · omega
  · have : p*x = p*y + 1 := by omega
    have e' := (Nat.dvd_add_iff_right (Nat.dvd_mul_right p y)).mpr (show p ∣ p*y+1 by rw [← this]; exact Nat.dvd_mul_right _ _)
    have := Nat.dvd_one.mp e'
    omega



/-- Beyond every bound there is a run of W+1 consecutive lengths
at which the unit numerator cannot occur, even with zero coefficients. -/
theorem arbitrarily_long (B W : Nat) :
    ∃ A, B < A ∧ ∀ n, A ≤ n → n ≤ A+W → ¬ Hit n := by
  let w := W+1
  obtain ⟨M,hM,hm⟩ := modulus (4*w+1)
  obtain ⟨a,b,hq,hd,h1,h2⟩ := returnPair M (B+20*w+20) hM
  let q := 2^(a+1)
  let t := 5^b
  have bounds : B+w < q ∧ 10*w+10 < q ∧ t ≤ q-w ∧ q+w < 2*t := by
    unfold q t
    omega
  have hp : Prime 5 := by
    have hc : ∀ d, d<6 → d ∣ 5 → d=1 ∨ d=5 := by decide
    exact ⟨by decide, fun d h => hc d (Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) h)) h⟩
  have ht : 0<t := Nat.pow_pos (by decide)
  by_cases e : ∃ i, q-w ≤ i ∧ i<q ∧ Hit i
  · obtain ⟨i,hi,hi',L,x,y,hL,ex⟩ := e
    refine ⟨q,by omega,?_⟩
    rintro j hj hj' ⟨D,z,v,hD,ez⟩
    have l := leftExtend (W:=w) hL hi' (by omega) bounds.2.1 hd hm
    have r := rightShrink (W:=w) hD hj (by omega) bounds.2.1 hd hm
    have dl := hL.2.1 t ht (by omega)
    have dd := hD.2.1 t ht (by omega)
    have u := unit hp (t:=t) (m:=b) rfl (by omega) hL.2.1 dl x y ex
    have s := unit hp (t:=t) (m:=b) rfl (by omega) hD.2.1 dd z v ez
    have eq : D=2*L := change (a:=a) l r
    rw [eq,Nat.mul_div_assoc _ dl,Nat.mul_mod] at s
    rcases u with hu|hu
    · rw [hu] at s; revert s; decide
    · have he : L/t%5=4 := Nat.succ.inj hu
      rw [he] at s; revert s; decide
  · exact ⟨q-w,by omega,fun n hn h' h => e ⟨n,hn,by omega,h⟩⟩

#print axioms arbitrarily_long
end LongGap317
