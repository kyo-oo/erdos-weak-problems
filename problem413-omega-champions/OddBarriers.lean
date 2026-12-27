/- Odd barriers in Erdős 413. Only the first three distances are
needed for the upper bound. -/
namespace Odd413
set_option maxHeartbeats 3000000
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


/-- A bound on the number of distinct prime divisors. -/
def Cap (m k : Nat) := ∀ L : List Nat, L.Nodup →
    (∀ p, p ∈ L → Prime p ∧ p ∣ m) → L.length ≤ k

def Barrier (n : Nat) := ∀ m, 0<m → m<n → Cap m (n-m)

private theorem squareLoss (t : Nat) (ht : 8<2^t) :
    ∃ p q, Prime p ∧ Prime q ∧ 3<p ∧ 3<q ∧ p≠q ∧
      3 ∣ 2^(2*t)-1 ∧ p ∣ 2^(2*t)-1 ∧ q ∣ 2^(2*t)-1 := by
  let y := 2^t
  obtain ⟨p,hp,hp3,dp⟩ := away t (y-1) ht (.inl (by change y-1+1=y; unfold y; omega))
  obtain ⟨q,hq,hq3,dq⟩ := away t (y+1) ht (.inr rfl)
  have e : 2^(2*t)-1=(y-1)*(y+1) := by
    rw [Nat.mul_comm 2 t,Nat.pow_mul]
    have h : y-1+1=y := by unfold y; omega
    have hh : y^2=(y-1)*(y+1)+1 := by generalize y-1=z at h ⊢; grind
    change y^2-1=_
    omega
  refine ⟨p,q,hp,hq,hp3,hq3,?_,?_,?_,?_⟩
  · intro he
    subst q
    have hd := Nat.dvd_sub dq dp
    rw [show y+1-(y-1)=2 by unfold y; omega] at hd
    have := Nat.le_of_dvd (by decide : 0<2) hd
    omega
  · have := parityPow (2*t)
    rw [if_pos (by omega)] at this
    omega
  · rw [e]; exact Nat.dvd_mul_right_of_dvd dp _
  · rw [e]; exact Nat.dvd_mul_left_of_dvd dq _

/-- Applies as soon as the distances 1, 2 and 3 allow at most
1, 2 and 3 distinct prime factors respectively. -/
theorem odd_bound {n : Nat} (hn : n%2=1) (h1 : Cap (n-1) 1)
    (h2 : Cap (n-2) 2) (h3 : Cap (n-3) 3) : n≤129 := by
  by_cases h : n≤129
  · exact h
  have h0 : One (n-1) := by
    intro p q hp hq dp dq
    by_cases g : p=q
    · exact g
    have := h1 [p,q] (by simp [g]) (by
      intro r hr
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl|rfl
      · exact ⟨hp,dp⟩
      · exact ⟨hq,dq⟩)
    contradiction
  obtain ⟨a,ha⟩ := even h0 (by omega) (by omega)
  let t := a/2
  have ht : 8<2^t := by
    by_cases e : 2^t≤8
    · have hh := Nat.mul_le_mul e e
      have g := Nat.pow_le_pow_right (by decide : 0<2) (show a≤t*2+1 by unfold t; omega)
      rw [Nat.pow_succ,Nat.pow_mul,Nat.pow_two] at g
      omega
    omega
  obtain ⟨p,q,hp,hq,hp3,hq3,ne,d3,dp,dq⟩ := squareLoss t ht
  by_cases e : a=2*t
  · rw [e] at ha
    have eq : n-2=2^(2*t)-1 := by omega
    rw [eq] at h2
    have := h2 [3,p,q] (by simp; omega) (by
      intro r hr
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl|rfl|rfl
      · exact ⟨p3,d3⟩
      · exact ⟨hp,dp⟩
      · exact ⟨hq,dq⟩)
    contradiction
  · rw [show a=2*t+1 by unfold t at *; omega,Nat.pow_succ] at ha
    have eq : n-3=(2^(2*t)-1)*2 := by omega
    rw [eq] at h3
    have := h3 [2,3,p,q] (by simp; omega) (by
      intro r hr
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl|rfl|rfl|rfl
      · exact ⟨p2,Nat.dvd_mul_left _ _⟩
      · exact ⟨p3,Nat.dvd_mul_right_of_dvd d3 _⟩
      · exact ⟨hp,Nat.dvd_mul_right_of_dvd dp _⟩
      · exact ⟨hq,Nat.dvd_mul_right_of_dvd dq _⟩)
    contradiction

#print axioms odd_bound

private def test (m p : Nat) : Bool :=
  decide (2≤p ∧ p∣m ∧ (2∣p → p=2) ∧ (3∣p → p=3) ∧ (5∣p → p=5) ∧ (7∣p → p=7))

private def candidates (m : Nat) := (List.range (m+1)).filter (test m)

private theorem cover {m k : Nat} (hm : 0<m) (hc : (candidates m).length≤k) :
    Cap m k := by
  intro L hL h
  have sub : L ⊆ candidates m := by
    intro p hp
    obtain ⟨pr,d⟩ := h p hp
    have e (i : Nat) (hi : 2≤i) (hd : i ∣ p) : p=i := by
      have := pr.2 i hd; omega
    apply List.mem_filter.mpr
    refine ⟨List.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_dvd hm d)),?_⟩
    exact decide_eq_true ⟨pr.1,d,e 2 (by decide),e 3 (by decide),e 5 (by decide),e 7 (by decide)⟩
  have bound (A B : List Nat) (na : A.Nodup) (s : A ⊆ B) : A.length≤B.length := by
    induction A generalizing B with
    | nil => simp
    | cons a A ih =>
      obtain ⟨hn,nd⟩ := List.nodup_cons.mp na
      have ha : a ∈ B := s (by simp)
      have he : A ⊆ B.erase a := by
        intro b hb
        have neq : b≠a := by intro e; subst b; contradiction
        exact (List.mem_erase_of_ne neq).mpr (s (by simp [hb]))
      have h1 := ih (B.erase a) nd he
      rw [List.length_erase_of_mem ha] at h1
      have h2 := List.length_pos_of_mem ha
      simp only [List.length_cons]
      omega
  exact Nat.le_trans (bound L (candidates m) hL sub) hc

def Listed (n : Nat) := n=3 ∨ n=5 ∨ n=9 ∨ n=17 ∨ n=33 ∨ n=65 ∨ n=129
instance (n : Nat) : Decidable (Listed n) := by unfold Listed; infer_instance

set_option maxHeartbeats 9000000 in
private theorem table : ∀ m, m<129 → (candidates m).length≤3 ∧
    (Listed (m+1) → (candidates m).length≤1) ∧
    (Listed (m+2) → (candidates m).length≤2) := by decide +kernel

theorem listed_barrier (n : Nat) (hn : Listed n) : Barrier n := by
  intro m hm hl
  have h := table m (by unfold Listed at hn; omega)
  apply cover hm
  by_cases e : n=m+1
  · subst n; have := h.2.1 hn; omega
  by_cases f : n=m+2
  · subst n; have := h.2.2 hn; omega
  omega

theorem odd_barriers {n : Nat} (h : 2≤n) (ho : n%2=1) :
    Barrier n ↔ Listed n := by
  refine ⟨fun b => ?_,listed_barrier n⟩
  by_cases e : n=3
  · exact Or.inl e
  have cap (i : Nat) (hi : 0<i) (hi' : i<n) : Cap (n-i) i := by
    have c := b (n-i) (by omega) (by omega)
    rw [show n-(n-i)=i by omega] at c
    exact c
  have le := odd_bound ho (cap 1 (by omega) (by omega))
    (cap 2 (by omega) (by omega)) (cap 3 (by omega) (by omega))
  have only : One (n-1) := by
    intro p q hp hq dp dq
    by_cases g : p=q
    · exact g
    have := cap 1 (by omega) (by omega) [p,q] (by simp [g]) (by
      intro r hr
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl|rfl
      · exact ⟨hp,dp⟩
      · exact ⟨hq,dq⟩)
    contradiction
  obtain ⟨a,ha⟩ := even only (by omega) (by omega)
  have lt : a<8 := by
    by_cases g : 8≤a
    · have := Nat.pow_le_pow_right (by decide : 0<2) g; omega
    omega
  have check : ∀ i, i<8 → 0<i → Listed (2^i+1) := by decide
  rw [show n=2^a+1 by omega]
  exact check a lt (by by_cases z : a=0; rw [z,Nat.pow_zero] at ha; omega; omega)

#print axioms listed_barrier
#print axioms odd_barriers
end Odd413
