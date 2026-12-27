/- Empty levels for rational strips in the coprime grid. -/
import Strip
namespace Rays1212
open Strip1212
set_option maxHeartbeats 2200000

def Near (a b W x y : Nat) := a*x≤b*y+W ∧ b*y≤a*x+W

def Supply (q W m : Nat) := ∀ d, 0<d → d≤W → Nat.Coprime d q → d ∣ m

theorem supply (q W : Nat) :
    ∃ m, 0<m ∧ Nat.Coprime m q ∧ Supply q W m := by
  induction W with
  | zero => exact ⟨1,by decide,by simp,fun d hd hl => by omega⟩
  | succ W ih =>
    obtain ⟨m,hm,cp,c⟩ := ih
    by_cases e : Nat.Coprime (W+1) q
    · refine ⟨m*(W+1),Nat.mul_pos hm (by omega),cp.mul_left e,?_⟩
      intro d hd hl g
      by_cases f : d=W+1
      · subst d; exact Nat.dvd_mul_left _ _
      exact Nat.dvd_mul_right_of_dvd (c d hd (by omega) g) _
    exact ⟨m,hm,cp,fun d hd hl g => c d hd (by
      by_cases f : d=W+1
      · subst d;contradiction
      omega) g⟩

private theorem unit {q : Nat} (h : q=5 ∨ 7≤q) :
    ∃ z, 1<z ∧ z+1<q ∧ Nat.Coprime z q := by
  by_cases e : q%2=1
  · exact ⟨2,by decide,by omega,by rw [Nat.coprime_iff_gcd_eq_one,Nat.gcd_rec,e];decide⟩
  by_cases f : q%4=0
  · let z := q/2-1
    have g : 1<z ∧ z+1<q ∧ z%2=1 ∧ q=2*z+2 := by unfold z;omega
    refine ⟨z,g.1,g.2.1,?_⟩
    have co : Nat.Coprime 2 z := by rw [Nat.coprime_iff_gcd_eq_one,Nat.gcd_rec,g.2.2.1];decide
    rw [Nat.coprime_iff_gcd_eq_one,show q=2+2*z by omega,Nat.gcd_add_mul_right_right]
    exact co.symm
  · let z := q/2-2
    have g : 1<z ∧ z+1<q ∧ z%2=1 ∧ q=2*z+4 := by unfold z;omega
    refine ⟨z,g.1,g.2.1,?_⟩
    have co : Nat.Coprime 2 z := by rw [Nat.coprime_iff_gcd_eq_one,Nat.gcd_rec,g.2.2.1];decide
    have co4 : Nat.Coprime 4 z := co.mul_left co
    rw [Nat.coprime_iff_gcd_eq_one,show q=4+2*z by omega,Nat.gcd_add_mul_right_right]
    exact co4.symm

theorem signed (a b : Nat) :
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

private theorem setup {q b : Nat} (h : q=5 ∨ 7≤q) (hb : Nat.Coprime b q) (W B : Nat) :
    ∃ s z v, B<s ∧ Supply q W s ∧ 1<z ∧ z+1<q ∧ Nat.Coprime z q ∧
      (b*s=q*v+z ∨ q*v=b*s+z) := by
  obtain ⟨z,hz,hz',co⟩ := unit h
  obtain ⟨m,hm,cp,c⟩ := supply q W
  obtain ⟨i,j,e⟩ := signed (b*m) q
  rw [(hb.mul_left cp).gcd_eq_one] at e
  let s := m*(i*z+q*(B+1))
  let v := j*z+b*m*(B+1)
  have lb : B<s := by
    have g := Nat.mul_le_mul_right (B+1) (show 1≤q by omega)
    have := Nat.le_mul_of_pos_left (i*z+q*(B+1)) hm
    unfold s;omega
  refine ⟨s,z,v,lb,fun d hd hl g => Nat.dvd_mul_right_of_dvd (c d hd hl g) _,
    hz,hz',co,?_⟩
  unfold s v
  rcases e with e|e
  · left; have := congrArg (· * z) e;grind
  · right;have := congrArg (· * z) e;grind

theorem close {q s W x y d : Nat} (hs : Supply q W s)
    (xy : x+y=s) (hc : Nat.Coprime x y) (hd : d≤W)
    (hq : 1<q)
    {u : Nat} (e : q*x=u*s+d ∨ u*s=q*x+d) (co : Nat.Coprime (u*s) q) :
    d=1 := by
  have cp : Nat.Coprime d q := by
    let g := Nat.gcd d q
    have dg : g ∣ d := Nat.gcd_dvd_left _ _
    have gg : g ∣ q := Nat.gcd_dvd_right _ _
    have di : g ∣ q*x := Nat.dvd_mul_right_of_dvd gg _
    have du : g ∣ u*s := by
      rcases e with e|e
      · rw [e] at di;exact (Nat.dvd_add_iff_left dg).mpr di
      · rw [e];exact Nat.dvd_add di dg
    have := Nat.dvd_gcd du gg
    rw [co.gcd_eq_one] at this
    exact Nat.dvd_one.mp this
  have hp : 0<d := by
    by_cases f : d=0
    · rw [f,Nat.coprime_iff_gcd_eq_one,Nat.gcd_zero_left] at cp;omega
    omega
  have dv := hs d hp hd cp
  have de := Nat.dvd_mul_left_of_dvd dv u
  have dx : d ∣ q*x := by
    rcases e with e|e
    · rw [e];exact Nat.dvd_add de (Nat.dvd_refl _)
    · rw [e] at de;exact (Nat.dvd_add_iff_left (Nat.dvd_refl d)).mpr de
  have dz := cp.dvd_of_dvd_mul_left dx
  rw [← xy] at dv
  have dy := (Nat.dvd_add_iff_right dz).mpr dv
  have := Nat.dvd_gcd dz dy
  rw [hc.gcd_eq_one] at this
  exact Nat.dvd_one.mp this

theorem empty {a b : Nat} (hab : Nat.Coprime a b) (h : a+b=5 ∨ 7≤a+b) (W B : Nat) :
    ∃ s, B<s ∧ ∀ x y, x+y=s → Nat.Coprime x y → Near a b W x y → False := by
  let q := a+b
  have hb : Nat.Coprime b q := by
    unfold q
    rw [Nat.coprime_iff_gcd_eq_one]
    exact (show Nat.gcd b (a+b)=1 by
      simpa using (Nat.gcd_add_mul_right_right b a 1).trans hab.symm.gcd_eq_one)
  obtain ⟨s,z,v,lb,hs,hz,hz',cc,r⟩ := setup h hb W B
  refine ⟨s,lb,?_⟩
  intro x y xy hc hw
  have co : Nat.Coprime (b*s) q := by
    let g := Nat.gcd (b*s) q
    have dg : g ∣ b*s := Nat.gcd_dvd_left _ _
    have gg : g ∣ q := Nat.gcd_dvd_right _ _
    have di : g ∣ q*v := Nat.dvd_mul_right_of_dvd gg _
    have du : g ∣ z := by
      rcases r with r|r
      · rw [r] at dg; exact (Nat.dvd_add_iff_right di).mpr dg
      · change g ∣ (a+b)*v at di
        rw [r] at di;exact (Nat.dvd_add_iff_right dg).mpr di
    have := Nat.dvd_gcd du gg
    rw [cc.gcd_eq_one] at this
    exact Nat.dvd_one.mp this
  let d := (a*x-b*y)+(b*y-a*x)
  have e : q*x=b*s+d ∨ b*s=q*x+d := by
    unfold q d
    rw [←xy,Nat.mul_add,Nat.add_mul]
    omega
  have hd : d≤W := by unfold d; unfold Near at hw; omega
  have hq : 1<q := by unfold q; omega
  have hd1 := close hs xy hc hd hq e co
  change b*s=q*v+z ∨ q*v=b*s+z at r
  by_cases f : x<v
  · have := Nat.mul_le_mul_left q (show x+1≤v by omega)
    rw [Nat.mul_add,Nat.mul_one] at this
    unfold q at *
    omega
  by_cases g : v<x
  · have := Nat.mul_le_mul_left q (show v+1≤x by omega)
    rw [Nat.mul_add,Nat.mul_one] at this
    unfold q at *
    omega
  rw [show x=v by omega] at e
  omega

theorem bounded {a b : Nat} (hab : Nat.Coprime a b) (h : a+b=5 ∨ 7≤a+b)
    (W : Nat) (x y : Nat → Nat)
    (hc : ∀ t, Nat.Coprime (x t) (y t))
    (he : ∀ t, Edge (x t) (y t) (x (t+1)) (y (t+1)))
    (hw : ∀ t, Near a b W (x t) (y t)) :
    ∃ s, ∀ t, x t+y t < s := by
  obtain ⟨s,h0,hs⟩ := empty hab h W (x 0+y 0)
  refine ⟨s,?_⟩
  intro t
  induction t with
  | zero => exact h0
  | succ t ih =>
    have h := he t
    by_cases e : x (t+1)+y (t+1)=s
    · exact (hs _ _ e (hc _) (hw _)).elim
    · unfold Edge at h; omega
#print axioms empty
#print axioms bounded
end Rays1212
