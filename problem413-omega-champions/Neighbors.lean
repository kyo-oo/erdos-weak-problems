/- Combine the first two windows in Erdos413 with the power-of-two
and power-of-three obstruction of Erdos961. -/
namespace Neighbors413
def Prime (p : Nat) := 2 ≤ p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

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


def One (x : Nat) :=
  ∀ p q, Prime p → Prime q → p ∣ x → q ∣ x → p=q
def Two (x : Nat) :=
  ∀ p q r, Prime p → Prime q → Prime r → p ∣ x → q ∣ x → r ∣ x →
    p=q ∨ q=r ∨ p=r

private theorem p2 : Prime 2 := by
  refine ⟨by decide,fun d hd => ?_⟩
  have := Nat.le_of_dvd (by decide) hd
  have h : d ≠ 0 := by intro e; subst d; contradiction
  omega
private theorem p3 : Prime 3 := by
  refine ⟨by decide,fun d hd => ?_⟩
  have := Nat.le_of_dvd (by decide) hd
  have h : d ≠ 0 := by intro e; subst d; contradiction
  have h2 : d ≠ 2 := by intro e; subst d; contradiction
  omega

private theorem pure (x p : Nat) (hx : 0 < x)
    (h : ∀ q, Prime q → q ∣ x → q=p) : ∃ a, x=p^a := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases e : x=1
    · exact ⟨0,by simp [e]⟩
    obtain ⟨q,hq,hd⟩ := factor x (by omega)
    have h2 := hq.1
    have he := h q hq hd
    obtain ⟨v,hv⟩ := hd
    have hvp : 0<v := by by_cases h0 : v=0; simp [h0] at hv; omega; omega
    have hvlt : v<x := by have := Nat.mul_le_mul_right v h2; omega
    obtain ⟨a,ha⟩ := ih v hvlt hvp (fun r hr hrd => h r hr
      (Nat.dvd_trans hrd (show v ∣ x by rw [hv]; exact Nat.dvd_mul_left _ _)))
    exact ⟨a+1,by rw [hv,ha,he,Nat.pow_succ,Nat.mul_comm]⟩

private theorem parityPow (a : Nat) : 2^a%3 = if a%2=0 then 1 else 2 := by
  induction a with
  | zero => decide
  | succ a ih =>
    rw [Nat.pow_succ,Nat.mul_mod,ih]
    split <;> split <;> first | decide | omega

private theorem small_even {u a : Nat} (hu : u%4=2) (hd : u ∣ 2^a) : u=2 := by
  let v := u/2
  have hv : v%2=1 := by unfold v; omega
  have hc : Nat.Coprime 2 v := by
    rw [Nat.coprime_iff_gcd_eq_one,Nat.gcd_rec,hv]; decide
  have hdiv := Nat.dvd_trans (show v ∣ u from ⟨2,by unfold v; omega⟩) hd
  have hg := (hc.pow_left a).gcd_eq_one
  rw [Nat.gcd_eq_right hdiv] at hg
  unfold v at hg
  omega

private theorem away (a z : Nat) (ha : 8 < 2^a) (hz : z+1=2^a ∨ z=2^a+1) :
    ∃ q, Prime q ∧ 3<q ∧ q ∣ z := by
  have hm : 2^a%8=0 := by
    have h3 : 3 ≤ a := by
      by_cases e : a=0 ∨ a=1 ∨ a=2
      · rcases e with e|e|e <;> subst a <;> contradiction
      · omega
    obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le h3
    rw [ht,Nat.pow_add]
    exact Nat.mul_mod_right 8 _
  apply Classical.byContradiction
  intro hx
  have h3 (p : Nat) (hp : Prime p) (hd : p ∣ z) : p=3 := by
    have h2 := hp.1
    have he : p≠2 := by intro e; subst p; omega
    by_cases e : 3<p
    · exact (hx ⟨p,hp,e,hd⟩).elim
    · omega
  obtain ⟨b,hb⟩ := pure z 3 (by omega) h3
  have mod9 (t : Nat) : 9^t%8=1 := by
    induction t with
    | zero => decide
    | succ t ih => rw [Nat.pow_succ,Nat.mul_mod,ih]
  by_cases e : b%2=0
  · let t := b/2
    let v := 3^t
    have he : b=2*t := by unfold t; omega
    have h8 : z%8=1 := by rw [hb,he,Nat.pow_mul]; exact mod9 t
    have h1 : z=2^a+1 := by omega
    have hv : v*v=z := by rw [hb,he,Nat.mul_comm 2 t,Nat.pow_mul,Nat.pow_two]
    have h4 : 4 ≤ v := by
      by_cases e : v ≤ 3
      · have := Nat.mul_le_mul e e; omega
      · omega
    have heq : (v-1)*(v+1)=2^a := by
      have hsub : v-1+1=v := by omega
      grind
    have hodd : v%2=1 := by
      by_cases h0 : 2 ∣ v
      · have := Nat.dvd_mul_right_of_dvd h0 v
        rw [hv] at this
        omega
      · omega
    rcases (show (v-1)%4=2 ∨ (v+1)%4=2 by omega) with h|h
    · have := small_even h (show v-1 ∣ 2^a from ⟨v+1,heq.symm⟩); omega
    · have := small_even h (show v+1 ∣ 2^a from ⟨v-1, by rw [Nat.mul_comm,heq]⟩); omega
  · have h8 : z%8=3 := by
      rw [hb,show b=2*(b/2)+1 by omega,Nat.pow_succ,Nat.pow_mul,Nat.mul_mod,mod9]
    omega

private theorem even {x : Nat} (h : One x) (hx : 0<x) (he : 2 ∣ x) :
    ∃ a, x=2^a :=
  pure x 2 hx (fun q hq hd => h q 2 hq p2 hd he)

private theorem notThree {a z : Nat} (ha : 8 < 2^a) (hz : z+1=2^a ∨ z=2^a+1)
    (h : One z) : ¬ 3 ∣ z := by
  obtain ⟨p,hp,h3,d⟩ := away a z ha hz
  intro hd
  have := h p 3 hp p3 d hd
  omega

/-- A pair of champions n and n+1 imposes these three prime counts
on n, n-1 and n-2 by the first two windows. -/
theorem pair_bound (n : Nat) (h0 : One n) (h1 : One (n-1)) (h2 : Two (n-2)) :
    n ≤ 17 := by
  by_cases h : n ≤ 17
  · exact h
  have hn : 17<n := by omega
  by_cases he : 2 ∣ n
  · obtain ⟨a,ha⟩ := even h0 (by omega) he
    have hf := notThree (a:=a) (by omega) (.inl (by omega)) h1
    have h3 : 3 ∣ n-2 := by
      have := parityPow a
      split at this <;> omega
    cases a with
    | zero => simp at ha; omega
    | succ a =>
      rw [Nat.pow_succ] at ha
      obtain ⟨p,hp,hbig,hd⟩ := away a (2^a-1) (by omega) (.inl (by omega))
      have hpd : p ∣ n-2 := by rw [show n-2=(2^a-1)*2 by omega]; exact Nat.dvd_mul_right_of_dvd hd _
      have := h2 2 3 p p2 p3 hp (by omega) h3 hpd
      omega
  · obtain ⟨a,ha⟩ := even h1 (by omega) (by omega)
    have hf := notThree (a:=a) (by omega) (.inr (by omega)) h0
    have hm := parityPow a
    have h3 : 3 ∣ n-2 := by split at hm <;> omega
    have ha2 : a%2=0 := by split at hm <;> omega
    let t := a/2
    let y := 2^t
    have heq : y*y=n-1 := by
      rw [ha,show a=t*2 by unfold t; omega,Nat.pow_mul,Nat.pow_two]
    have hy : 8 < y := by
      have h5 : 5 ≤ y := by
        by_cases e : y ≤ 4
        · have := Nat.mul_le_mul e e; omega
        · omega
      have ht : 3 ≤ t := by
        by_cases e : t=0 ∨ t=1 ∨ t=2
        · rcases e with e|e|e <;> unfold y at h5 <;> rw [e] at h5 <;> contradiction
        · omega
      obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le ht
      have he8 : 8 ∣ y := by unfold y; rw [hu,Nat.pow_add]; exact Nat.dvd_mul_right 8 _
      by_cases e : y=8
      · rw [e] at heq
        have en : n=65 := by omega
        obtain ⟨p,hp,dp⟩ := factor 5 (by decide)
        obtain ⟨q,hq,dq⟩ := factor 13 (by decide)
        have ee := h0 p q hp hq (Nat.dvd_trans dp (by rw [en]; decide))
            (Nat.dvd_trans dq (by rw [en]; decide))
        subst q
        have d := Nat.dvd_gcd dp dq
        have := Nat.le_of_dvd (show 0 < Nat.gcd 5 13 by decide) d
        have := hp.1
        have hg : Nat.gcd 5 13=1 := by decide
        omega
      · omega
    obtain ⟨p,hp,hp3,dp⟩ := away t (y-1) hy (.inl (by change y-1+1=y; omega))
    obtain ⟨q,hq,hq3,dq⟩ := away t (y+1) hy (.inr rfl)
    have e : n-2=(y-1)*(y+1) := by
      have hy' : y-1+1=y := by omega
      have hnn : n-2+1=n-1 := by omega
      grind
    have d1 : p ∣ n-2 := by rw [e]; exact Nat.dvd_mul_right_of_dvd dp _
    have d2 : q ∣ n-2 := by rw [e]; exact Nat.dvd_mul_left_of_dvd dq _
    have := h2 3 p q p3 hp hq h3 d1 d2
    have eq : p=q := by omega
    subst q
    have hd := Nat.dvd_sub dq dp
    rw [show y+1-(y-1)=2 by omega] at hd
    have := Nat.le_of_dvd (by decide : 0<2) hd
    omega
#print axioms pair_bound
end Neighbors413
