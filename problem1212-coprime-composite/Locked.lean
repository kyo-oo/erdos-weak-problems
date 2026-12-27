import Rays
/- At a surviving crossing of one of these levels, both increasing steps
   leave the coprime graph. This includes the small sums 3, 4 and 6. -/
namespace Rays1212
open Strip1212
set_option maxHeartbeats 2600000

theorem lock {q : Nat} (hq : 3≤q) (W B : Nat) :
    ∃ s t, B+q<s ∧ Supply q W s ∧ s+q+1=q*q*t := by
  obtain ⟨m,hm,cp,c⟩ := supply q W
  obtain ⟨i,j,e⟩ := signed m (q*q)
  rw [(cp.mul_right cp).gcd_eq_one] at e
  let L := B+q+1
  have lb (u : Nat) : B+q<m*(i*u+q*q*L) := by
    have := Nat.le_mul_of_pos_left L (show 0<q*q by exact Nat.mul_pos (by omega) (by omega))
    have := Nat.le_mul_of_pos_left (i*u+q*q*L) hm
    unfold L at *;omega
  rcases e with e|e
  · let u := q*q-(q+1)
    have h : u+(q+1)=q*q := by
      have := Nat.mul_le_mul_right q (show 2≤q by omega)
      unfold u;omega
    refine ⟨_,j*u+1+m*L,lb u,fun d hd hl g => Nat.dvd_mul_right_of_dvd (c d hd hl g) _,?_⟩
    have := congrArg (· * u) e
    grind
  · refine ⟨_,j*(q+1)+m*L,lb (q+1),fun d hd hl g => Nat.dvd_mul_right_of_dvd (c d hd hl g) _,?_⟩
    have := congrArg (· * (q+1)) e
    grind

theorem no_exit {a W s t x y X Y : Nat} (ha : 2≤a)
    (lb : a+1<s) (hs : Supply (a+1) W s) (r : s+(a+1)+1=(a+1)*(a+1)*t)
    (xy : x+y=s) (hc : Nat.Coprime x y) (hw : Near a 1 W x y)
    (he : Edge x y X Y) (gt : s<X+Y) (hc' : Nat.Coprime X Y) : False := by
  let q := a+1
  have hq : 3≤q := by unfold q;omega
  change s+q+1=q*q*t at r
  have co : Nat.Coprime (1*s) q := by
    rw [Nat.one_mul]
    let g := Nat.gcd s q
    have gg : g ∣ q := Nat.gcd_dvd_right _ _
    have dg : g ∣ s+q := Nat.dvd_add (Nat.gcd_dvd_left _ _) gg
    have di : g ∣ q*q*t := Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_right_of_dvd gg _) _
    rw [← r] at di
    exact Nat.dvd_one.mp ((Nat.dvd_add_iff_right dg).mpr di)
  let d := (a*x-y)+(y-a*x)
  have e : q*x=1*s+d ∨ 1*s=q*x+d := by
    unfold q d
    rw [Nat.add_mul,Nat.one_mul,Nat.one_mul];omega
  have hd : d≤W := by unfold d; simp only [Near,Nat.one_mul] at hw; omega
  have hd1 := close hs xy hc hd (by omega : 1<q) e co
  rw [hd1,Nat.one_mul] at e
  have h1 : q*x=s+1 := by
    rcases e with e|e
    · exact e
    · have eq : q*(x+1)+2=q*q*t := by rw [Nat.mul_add,Nat.mul_one];omega
      have d2 : q ∣ 2 := (Nat.dvd_add_iff_right (Nat.dvd_mul_right q (x+1))).mpr
        (by rw [eq];exact Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_right _ _) _)
      have := Nat.le_of_dvd (by decide : 0<2) d2
      omega
  have hx : x+1=q*t := by
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0<q)
    rw [Nat.mul_add,Nat.mul_one,←Nat.mul_assoc];omega
  have h2 : 1<x := by
    by_cases f : x≤1
    · have := Nat.mul_le_mul_left q f
      rw [Nat.mul_one] at this
      unfold q at *;omega
    omega
  have out : (X=x+1 ∧ Y=y) ∨ (X=x ∧ Y=y+1) := by unfold Edge at he;omega
  rcases out with ⟨hX,hY⟩|⟨hX,hY⟩ <;> subst X <;> subst Y
  · have dv : q ∣ x+1 := ⟨t,hx⟩
    have dy : q ∣ y := (Nat.dvd_add_iff_right dv).mpr (by
      rw [show x+1+y=q*x by omega];exact Nat.dvd_mul_right _ _)
    have := Nat.dvd_gcd dv dy
    rw [hc'.gcd_eq_one] at this
    have := Nat.dvd_one.mp this
    omega
  · have dy : x ∣ y+1 := (Nat.dvd_add_iff_right (Nat.dvd_refl x)).mpr (by
      rw [show x+(y+1)=q*x by omega];exact Nat.dvd_mul_left _ _)
    have := Nat.dvd_gcd (Nat.dvd_refl x) dy
    rw [hc'.gcd_eq_one] at this
    have := Nat.dvd_one.mp this
    omega

theorem integer_slope {a : Nat} (ha : 2≤a) (W : Nat) (x y : Nat → Nat)
    (hc : ∀ t, Nat.Coprime (x t) (y t))
    (he : ∀ t, Edge (x t) (y t) (x (t+1)) (y (t+1)))
    (hw : ∀ t, Near a 1 W (x t) (y t)) :
    ∃ s, ∀ t, x t+y t < s := by
  obtain ⟨s,u,h0,hs,r⟩ := lock (q:=a+1) (by omega) W (x 0+y 0)
  refine ⟨s+1,?_⟩
  intro t
  induction t with
  | zero => omega
  | succ t ih =>
    have h := he t
    by_cases e : s<x (t+1)+y (t+1)
    · have eq : x t+y t=s := by unfold Edge at h;omega
      exact (no_exit ha (by omega) hs r eq (hc t) (hw _) h e (hc _)).elim
    omega

#print axioms lock
#print axioms no_exit
#print axioms integer_slope
end Rays1212
