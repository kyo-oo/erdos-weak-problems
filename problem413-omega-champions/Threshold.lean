import OddBarriers
namespace Odd413
set_option maxHeartbeats 2800000

/-- The barrier inequality with weight a/b on the number of distinct
prime divisors, cleared of denominators. -/
def Weighted (a b n : Nat) := ∀ m, 0<m → m<n →
    ∀ L : List Nat, L.Nodup → (∀ p, p ∈ L → Prime p ∧ p ∣ m) →
      a*L.length ≤ b*(n-m)

private theorem cop {p k : Nat} (hp : Prime p) (hk : ¬ p ∣ k) : p.Coprime k := by
  rcases hp.2 _ (Nat.gcd_dvd_left p k) with h|h
  · exact h
  · exact (hk (h ▸ Nat.gcd_dvd_right p k)).elim


private theorem short (m : Nat) (hm : 0<m) (L : List Nat) (nd : L.Nodup)
    (h : ∀ p, p ∈ L → Prime p ∧ p ∣ m) : 2^L.length ≤ m := by
  induction L generalizing m with
  | nil => simp; omega
  | cons p L ih =>
    obtain ⟨hp, k,hk⟩ := h p (by simp)
    obtain ⟨hn,nd'⟩ := List.nodup_cons.mp nd
    have hk' : 0<k := by by_cases e : k=0; rw [e,Nat.mul_zero] at hk; omega; omega
    have g := ih k hk' nd' (by
      intro q hq
      obtain ⟨pr,d⟩ := h q (by simp [hq])
      have ne : ¬ q ∣ p := by
        intro f
        rcases hp.2 q f with he|he
        · have := pr.1; omega
        · subst q; contradiction
      rw [hk] at d
      exact ⟨pr,(cop pr ne).dvd_of_dvd_mul_left d⟩)
    rw [List.length_cons,Nat.pow_succ,hk,Nat.mul_comm p k]
    exact Nat.mul_le_mul g hp.1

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


set_option maxHeartbeats 8000000 in
private theorem edge : ∀ i, i<6 → 3*(candidates (512-i)).length≤4*(i+1) ∧
    2*(candidates (256-i)).length≤3*(i+1) := by decide +kernel

theorem witness513 : Weighted 3 4 513 := by
  intro m hm hl L nd h
  by_cases e : 507≤m
  · have g := (edge (512-m) (by omega)).1
    rw [show 512-(512-m)=m by omega] at g
    have := cover hm (Nat.le_refl _) L nd h
    omega
  have d := short m hm L nd h
  by_cases f : 10≤L.length
  · have := Nat.pow_le_pow_right (by decide : 0<2) f; omega
  omega

theorem witness257 : Weighted 2 3 257 := by
  intro m hm hl L nd h
  by_cases e : 251≤m
  · have g := (edge (256-m) (by omega)).2
    rw [show 256-(256-m)=m by omega] at g
    have := cover hm (Nat.le_refl _) L nd h
    omega
  have d := short m hm L nd h
  by_cases f : 9≤L.length
  · have := Nat.pow_le_pow_right (by decide : 0<2) f; omega
  omega

private theorem at_distance {a b n : Nat} (_ha : 0<a) (w : Weighted a b n)
    (i : Nat) (hi : 0<i) (h : i<n) (e : b*i<a*(i+1)) : Cap (n-i) i := by
  intro L nd hs
  have g := w (n-i) (by omega) (by omega) L nd hs
  rw [show n-(n-i)=i by omega] at g
  by_cases f : i+1≤L.length
  · have := Nat.mul_le_mul_left a f; omega
  omega

theorem beyond {a b n : Nat} (cut : 3*b<4*a) (ho : n%2=1) (w : Weighted a b n) : n≤129 := by
  by_cases e : n≤3
  · omega
  exact odd_bound ho (at_distance (by omega) w 1 (by omega) (by omega) (by omega))
    (at_distance (by omega) w 2 (by omega) (by omega) (by omega))
    (at_distance (by omega) w 3 (by omega) (by omega) (by omega))

private theorem weaken {a b c d n : Nat} (hd : 0<d) (h : a*d≤b*c)
    (w : Weighted c d n) : Weighted a b n := by
  intro m hm hl L nd hs
  have g := Nat.mul_le_mul_left b (w m hm hl L nd hs)
  have f := Nat.mul_le_mul_right L.length h
  apply Nat.le_of_mul_le_mul_left _ hd
  rw [show d*(a*L.length)=a*d*L.length by grind,
      show d*(b*(n-m))=b*(d*(n-m)) by grind]
  rw [Nat.mul_assoc b c] at f
  exact Nat.le_trans f g

/-- Sharp rational threshold for excluding every odd barrier above 129. -/
theorem threshold (a b : Nat) (_hb : 0<b) :
    (∀ n, n%2=1 → Weighted a b n → n≤129) ↔ 3*b<4*a := by
  refine ⟨fun h => ?_,fun h n ho w => beyond h ho w⟩
  by_cases h' : 3*b<4*a
  · exact h'
  have := h 513 (by decide) (weaken (by decide) (by omega) witness513)
  omega

#print axioms witness513
#print axioms witness257
#print axioms threshold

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


private theorem p2 : Prime 2 := by
  refine ⟨by decide,fun d hd => ?_⟩
  have := Nat.le_of_dvd (by decide) hd
  have h : d ≠ 0 := by intro e; subst d; contradiction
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


private theorem even {x : Nat} (h : One x) (hx : 0<x) (he : 2 ∣ x) :
    ∃ a, x=2^a :=
  pure x 2 hx (fun q hq hd => h q 2 hq p2 hd he)




private theorem first {a b n : Nat} (cut : b<2*a) (ho : n%2=1) (hn : 129<n)
    (hl : n<513) (w : Weighted a b n) : n=257 := by
  have h1 := at_distance (by omega) w 1 (by omega) (by omega) (by omega)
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
  obtain ⟨k,hk⟩ := even h0 (by omega) (by omega)
  by_cases e : k≤7
  · have := Nat.pow_le_pow_right (by decide : 0<2) e; omega
  by_cases f : 9≤k
  · have := Nat.pow_le_pow_right (by decide : 0<2) f; omega
  rw [show k=8 by omega] at hk
  omega

private theorem cost257 {a b : Nat} (w : Weighted a b 257) : 3*a≤2*b := by
  have pp (p : Nat) (h : 2≤p) (c : ∀ d, d≤p → d ∣ p → d=1 ∨ d=p) : Prime p :=
    ⟨h, fun d dd => c d (Nat.le_of_dvd (by omega) dd) dd⟩
  have h := w 255 (by decide) (by decide) [3,5,17] (by decide) (by
    intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl <;> exact ⟨pp _ (by decide) (by decide),by decide⟩)
  change a*3≤b*2 at h
  omega

theorem first_after_129 (a b : Nat) (lo : b<2*a) (hi : 4*a≤3*b) :
    ∃ n, 129<n ∧ n%2=1 ∧ Weighted a b n ∧
      (∀ m, 129<m → m%2=1 → Weighted a b m → n≤m) ∧
      n=(if 3*a≤2*b then 257 else 513) := by
  by_cases e : 3*a≤2*b
  · refine ⟨257,by decide,by decide,weaken (by decide) (by omega) witness257,?_,by simp [e]⟩
    intro m hm ho w
    by_cases g : m<513
    · have := first lo ho hm g w; omega
    omega
  · refine ⟨513,by decide,by decide,weaken (by decide) (by omega) witness513,?_,by simp [e]⟩
    intro m hm ho w
    by_cases g : m<513
    · rw [first lo ho hm g w] at w
      exact (e (cost257 w)).elim
    omega

#print axioms first_after_129
end Odd413
