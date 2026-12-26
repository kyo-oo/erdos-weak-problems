/- Barriers on lines of constant coordinate sum. Works even in the
larger graph without any composite-coordinate restriction. -/
namespace Strip1212

def Edge (a b x y : Nat) :=
  (a+1=x ∧ b=y) ∨ (x+1=a ∧ b=y) ∨ (b+1=y ∧ a=x) ∨ (y+1=b ∧ a=x)

def Barrier (W s : Nat) := 7 ≤ s ∧ s%4=3 ∧ ∀ d, d ≤ W → d%2=1 → d ∣ s

private theorem modulus (W : Nat) :
    ∃ m, m%2=1 ∧ ∀ d, d ≤ W → d%2=1 → d ∣ m := by
  induction W with
  | zero => exact ⟨1, rfl, fun d hd ho => by omega⟩
  | succ W ih =>
    obtain ⟨m,hm,h⟩ := ih
    by_cases he : (W+1)%2=1
    · refine ⟨m*(W+1),by rw [Nat.mul_mod,hm,he],?_⟩
      intro d hd ho
      by_cases e : d=W+1
      · subst d; exact Nat.dvd_mul_left _ _
      · exact Nat.dvd_trans (h d (by omega) ho) (Nat.dvd_mul_right _ _)
    · exact ⟨m,hm,fun d hd ho => h d (by omega) ho⟩

theorem barriers (W B : Nat) : ∃ s, B < s ∧ Barrier W s := by
  obtain ⟨m,hm,h⟩ := modulus W
  have he : (m*m)%4=1 := by
    rw [Nat.mul_mod]
    rcases (show m%4=1 ∨ m%4=3 by omega) with e|e <;> rw [e] <;> decide
  let s := m*m*(4*B+7)
  have hle : 4*B+7 ≤ s := Nat.le_mul_of_pos_left _ (by omega)
  refine ⟨s,by omega,by omega,?_,?_⟩
  · unfold s
    rw [Nat.mul_mod,he,show (4*B+7)%4=3 by omega]
  · exact fun d hd ho => Nat.dvd_trans (h d hd ho)
      (Nat.dvd_trans (Nat.dvd_mul_right _ _) (Nat.dvd_mul_right _ _))

private theorem near {x y W : Nat} (h : Barrier W (x+y)) (hc : Nat.Coprime x y)
    (hxy : x ≤ y) (hw : y ≤ x+W) : y=x+1 := by
  have he := h.2.1
  let d := y-x
  have hd : d%2=1 := by unfold d; omega
  have hs := h.2.2 d (by unfold d; omega) hd
  have ht : d ∣ 2*x := by
    rw [show x+y=d+2*x by unfold d; omega] at hs
    exact (Nat.dvd_add_iff_right (Nat.dvd_refl d)).mpr hs
  have ho : Nat.Coprime 2 d := by
    rw [Nat.coprime_iff_gcd_eq_one,Nat.gcd_rec,hd]; decide
  have hx := ho.symm.dvd_of_dvd_mul_left ht
  have hy : d ∣ y := by rw [show y=x+d by unfold d; omega]; exact Nat.dvd_add hx (Nat.dvd_refl _)
  have h1 := Nat.dvd_gcd hx hy
  rw [hc.gcd_eq_one] at h1
  have := Nat.dvd_one.mp h1
  unfold d at *
  omega

theorem sealed {W a b x y : Nat} (h : Barrier W (x+y)) (hp : Nat.Coprime a b)
    (hc : Nat.Coprime x y) (he : Edge a b x y) (hl : a+b < x+y)
    (hw : x ≤ y+W) (hw' : y ≤ x+W) : False := by
  have h7 := h.1
  have hs := h.2.1
  have hh : y=x+1 ∨ x=y+1 := by
    by_cases e : x ≤ y
    · exact .inl (near h hc e hw')
    · rw [Nat.add_comm] at h
      exact .inr (near h hc.symm (by omega) hw)
  unfold Edge at he
  by_cases e : a=b
  · subst a
    have hu := hp.gcd_eq_one
    rw [Nat.gcd_self] at hu
    omega
  · have hd := Nat.dvd_gcd (show 2 ∣ a by omega) (show 2 ∣ b by omega)
    rw [hp.gcd_eq_one] at hd
    omega

theorem bounded (W : Nat) (x y : Nat → Nat)
    (hc : ∀ t, Nat.Coprime (x t) (y t))
    (he : ∀ t, Edge (x t) (y t) (x (t+1)) (y (t+1)))
    (hw : ∀ t, x t ≤ y t+W ∧ y t ≤ x t+W) :
    ∃ s, ∀ t, x t+y t < s := by
  obtain ⟨s,h0,hs⟩ := barriers W (x 0+y 0)
  refine ⟨s,?_⟩
  intro t
  induction t with
  | zero => exact h0
  | succ t ih =>
    have h := he t
    by_cases e : x (t+1)+y (t+1)=s
    · rw [← e] at hs
      exact (sealed hs (hc t) (hc _) h (by omega) (hw _).1 (hw _).2).elim
    · unfold Edge at h
      omega
#print axioms barriers
#print axioms bounded
end Strip1212
