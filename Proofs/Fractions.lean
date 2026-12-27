import Init

namespace Nine.Fractions
set_option maxHeartbeats 900000

def Equation (n x y z : Nat) := 4*x*y*z = n*(y*z+x*z+x*y)
def Solvable (n : Nat) := ∃ x y z, 0<x ∧ 0<y ∧ 0<z ∧ Equation n x y z

theorem ordered {n : Nat} (g : Solvable n) :
    ∃ x y z, 0<x ∧ x≤y ∧ y≤z ∧ Equation n x y z := by
  obtain ⟨x,y,z,px,py,pz,e⟩ := g
  unfold Equation at *
  cases Nat.le_total x y with
  | inl xy =>
    cases Nat.le_total y z with
    | inl yz => exact ⟨x,y,z,px,xy,yz,e⟩
    | inr zy =>
      cases Nat.le_total x z with
      | inl xz => exact ⟨x,z,y,px,xz,zy,by grind⟩
      | inr zx => exact ⟨z,x,y,pz,zx,xy,by grind⟩
  | inr yx =>
    cases Nat.le_total x z with
    | inl xz => exact ⟨y,x,z,py,yx,xz,by grind⟩
    | inr zx =>
      cases Nat.le_total y z with
      | inl yz => exact ⟨y,z,x,py,yz,zx,by grind⟩
      | inr zy => exact ⟨z,y,x,pz,zy,yx,by grind⟩

def Row (n x r s : Nat) :=
  n < 4*x ∧ 4*x ≤ 3*n ∧ 0<r ∧ r≤n*x ∧ r*s=(n*x)*(n*x) ∧
    (4*x-n) ∣ r+n*x ∧ (4*x-n) ∣ s+n*x

theorem to_row {n : Nat} (p : 0<n) (h : Solvable n) : ∃ x r s, Row n x r s := by
  obtain ⟨x,y,z,px,xy,yz,e⟩ := ordered h
  unfold Equation at e
  have py : 0<y := by omega
  have pz : 0<z := by omega
  have nz := Nat.mul_pos py pz
  have u : 4*x ≤ 3*n := by
    apply Nat.le_of_mul_le_mul_right _ nz
    have a := Nat.mul_le_mul_right z xy
    have b := Nat.mul_le_mul_left y (show x≤z by omega)
    rw [Nat.mul_comm y x] at b
    have c := Nat.mul_le_mul_left n (show y*z+x*z+x*y ≤ 3*(y*z) by omega)
    grind
  have v : n < 4*x := by
    have a := Nat.mul_pos px pz
    have b := Nat.mul_lt_mul_of_pos_left (show y*z < y*z+x*z+x*y by omega) p
    exact Nat.lt_of_mul_lt_mul_right (show n*(y*z)<4*x*(y*z) by grind)
  let d := 4*x-n
  let w := n*x
  have pd : 0<d := by unfold d; omega
  have pw : 0<w := Nat.mul_pos p px
  have f : d*y*z = w*z + w*y := by
    have : d+n=4*x := by unfold d; omega
    unfold w
    rw [← this] at e
    grind
  have l : w < d*y := by
    refine Nat.lt_of_mul_lt_mul_right (show w*z<d*y*z from ?_)
    have := Nat.mul_pos pw py
    omega
  have b := Nat.mul_le_mul_left d yz
  let r := d*y-w
  let s := d*z-w
  have er : r+w=d*y := by unfold r;omega
  have es : s+w=d*z := by unfold s;omega
  have mult : r*s=w*w := by
    have m := congrArg (fun k => d*k) f
    have c : (r+w)*(s+w)=w*(s+w)+w*(r+w) := by rw [er,es];grind
    grind
  have rr : r≤w := by
    by_cases o : r≤w
    · exact o
    have a := Nat.mul_lt_mul_of_pos_right (show w<r by omega) pw
    have g := Nat.mul_le_mul_left r (show w≤s by omega)
    omega
  exact ⟨x,r,s,v,u,by unfold r;omega,rr,mult,⟨y,er⟩,⟨z,es⟩⟩

theorem of_row {n x r s : Nat} (p : 0<n) (h : Row n x r s) : Solvable n := by
  obtain ⟨v,_,_,_,mult,⟨y,er⟩,⟨z,es⟩⟩ := h
  let d := 4*x-n
  let w := n*x
  have pd : 0<d := by unfold d;omega
  have px : 0<x := by omega
  have pw : 0<n*x := Nat.mul_pos p px
  have py : 0<y := by
    by_cases g : y=0
    · rw [g,Nat.mul_zero] at er;omega
    omega
  have pz : 0<z := by
    by_cases g : z=0
    · rw [g,Nat.mul_zero] at es;omega
    omega
  refine ⟨x,y,z,px,py,pz,?_⟩
  change r+w=d*y at er
  change s+w=d*z at es
  change r*s=w*w at mult
  have c : (d*y)*(d*z)=w*(d*z)+w*(d*y) := by rw [← er,← es];grind
  have f : d*y*z=w*z+w*y := Nat.eq_of_mul_eq_mul_left pd (by grind)
  have e : d+n=4*x := by unfold d;omega
  unfold Equation
  rw [← e]
  unfold w at f
  grind

theorem bounded_iff {n : Nat} (p : 0<n) :
    Solvable n ↔ ∃ x r, Row n x r ((n*x)*(n*x)/r) := by
  constructor
  · intro h
    obtain ⟨x,r,s,hr⟩ := to_row p h
    have eq : (n*x)*(n*x)/r = s := by
      rw [← hr.2.2.2.2.1,Nat.mul_div_cancel_left _ hr.2.2.1]
    exact ⟨x,r,by rw [eq]; exact hr⟩
  · rintro ⟨x,r,g⟩
    exact of_row p g

#print axioms bounded_iff
end Nine.Fractions
