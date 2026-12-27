import Counts
/- The only prime powers that may change a reduced product quotient
are below the block length and divide neither its length nor its shift. -/
namespace Reduced677
open Ratio389 Separation677 Layers
set_option maxHeartbeats 2400000

def Cover (k d F : Nat) := ∀ i, 0<i → i<k → i ∣ Nat.lcm d k * F

theorem lcm_value {p d k : Nat} (hp : Prime p) (hd : 0<d) (hk : 0<k) :
    val p (Nat.lcm d k)=max (val p d) (val p k) := by
  have e := Nat.gcd_mul_lcm d k
  have g := Nat.mul_pos hd hk
  rw [← e] at g
  have hg := Nat.pos_of_mul_pos_right g
  have hl := Nat.pos_of_mul_pos_left g
  have h := congrArg (val p) e
  rw [vmul hp hg hl,vmul hp hd hk] at h
  have a := mono hp hg hd (Nat.gcd_dvd_left d k)
  have b := mono hp hg hk (Nat.gcd_dvd_right d k)
  have c : min (val p d) (val p k) ≤ val p (Nat.gcd d k) := by
    apply (power hp hg).mp
    exact Nat.dvd_gcd ((power hp hd).mpr (by omega)) ((power hp hk).mpr (by omega))
  omega

theorem depth {p x : Nat} (hp : Prime p) (hx : 0<x) : val p x < x := by
  have h := Nat.le_of_dvd hx ((power hp hx).mpr (Nat.le_refl _))
  have g (j : Nat) : j<p^j := by
    induction j with
    | zero => simp
    | succ j ih =>
      have := Nat.mul_le_mul_left (p^j) hp.1
      rw [Nat.pow_succ]
      omega
  exact Nat.lt_of_lt_of_le (g _) h

private theorem compare_sums {x y : Nat → Nat} (b f : Nat)
    (h : ∀ j, 0<j → x j≤y j+1)
    (same : ∀ j, 0<j → j≤b ∨ b+f<j → x j=y j)
    (e : Nat) : sumTo x e ≤ sumTo y e+f := by
  have aux (r : Nat) : sumTo x r ≤ sumTo y r + min f (r-b) := by
    induction r with
    | zero => simp [sumTo]
    | succ r ih =>
      rw [sumTo,sumTo]
      by_cases g : r+1≤b ∨ b+f<r+1
      · rw [same _ (by omega) g]; omega
      have := h (r+1) (by omega)
      omega
  have := aux e
  omega

private theorem divides (n k i : Nat) (h : i < k) : n+i ∣ prodRange n k := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [prodRange]
    by_cases e : i=k
    · subst i; exact Nat.dvd_mul_right _ _
    · exact Nat.dvd_trans (ih (by omega)) (Nat.dvd_mul_left _ _)

theorem product_bound {n d k F L : Nat} (hn : 0<n) (hd : 0<d)
    (hk : 0<k) (hf : 0<F) (c : Cover k d F)
    (a : Window n k L) (b : Window (n+d) k L) :
    prodRange n k ∣ prodRange (n+d) k*F ∧
    prodRange (n+d) k ∣ prodRange n k*F := by
  have h1 := pos hn k
  have h2 := pos (show 0<n+d by omega) k
  have hl : 0<L := by
    have := a.2 _ (divides n k)
    by_cases z : L=0
    · rw [z] at this; simp at this;omega
    omega
  have aux (p : Nat) (hp : Prime p) :
      val p (prodRange n k)≤val p (prodRange (n+d) k)+val p F ∧
      val p (prodRange (n+d) k)≤val p (prodRange n k)+val p F := by
    let u := max (val p d) (val p k)
    let e := n+d+k
    have hq := Nat.pos_of_mul_pos_left (show 0<Nat.gcd d k * Nat.lcm d k by rw [Nat.gcd_mul_lcm]; exact Nat.mul_pos hd hk)
    have same (j : Nat) (hj : 0<j) (g : j≤u ∨ u+val p F<j) :
        hits (p^j) n k=hits (p^j) (n+d) k := by
      rcases g with g|g
      · apply stable (high hp hj) hn
        unfold u at g
        rw [power hp hd,power hp hk];omega
      · apply long_power hp hj hl hn (by omega) _ a b
        by_cases f : p^j<k
        · have t := (power hp (Nat.mul_pos hq hf)).mp (c _ (by have := high hp hj; omega) f)
          rw [vmul hp hq hf,lcm_value hp hd hk] at t
          unfold u at g
          omega
        omega
    rw [product_layers hp hn k e (fun i hi => by
      have := depth hp (show 0<n+i by omega); unfold e; omega),
      product_layers hp (show 0<n+d by omega) k e (fun i hi => by
      have := depth hp (show 0<n+d+i by omega); unfold e; omega)]
    exact ⟨compare_sums u _ (fun j hj => diff (high hp hj) hn (by omega) k) same e,
      compare_sums u _ (fun j hj => diff (high hp hj) (by omega) hn k)
        (fun j hj g => (same j hj g).symm) e⟩
  exact ⟨dvd_all h1 (Nat.mul_pos h2 hf) (fun p hp => by rw [vmul hp h2 hf];exact (aux p hp).1),
    dvd_all h2 (Nat.mul_pos h1 hf) (fun p hp => by rw [vmul hp h1 hf];exact (aux p hp).2)⟩

/-- The two coprime factors of the reduced product ratio divide
the cover together. The comparison also records the exact gap. -/
theorem reduced {n d k F L : Nat} (hn : 0<n) (hd : 0<d)
    (hk : 0<k) (hf : 0<F) (c : Cover k d F)
    (w : Window n k L) (w' : Window (n+d) k L) :
    ∃ a b g, 0<a ∧ a<b ∧ Nat.Coprime a b ∧ a*b ∣ F ∧
      prodRange n k=g*a ∧ prodRange (n+d) k=g*b ∧
      (2*n+d)*(b-a) ≤ k*d*(a+b) := by
  obtain ⟨d1,d2⟩ := product_bound hn hd hk hf c w w'
  let x := prodRange n k
  let y := prodRange (n+d) k
  let g := Nat.gcd x y
  have hx : 0<x := pos hn k
  have hy : 0<y := pos (by omega) k
  have dg : g ∣ x := Nat.gcd_dvd_left _ _
  have dh : g ∣ y := Nat.gcd_dvd_right _ _
  have hg : 0<g := by by_cases h : g=0; rw [h] at dg; simp at dg;omega;omega
  let a := x/g
  let b := y/g
  have ea : prodRange n k=g*a := (Nat.mul_div_cancel' dg).symm
  have eb : prodRange (n+d) k=g*b := (Nat.mul_div_cancel' dh).symm
  have co : Nat.Coprime a b := Nat.coprime_div_gcd_div_gcd hg
  have hs := strict hn hd hk
  rw [ea,eb] at hs
  have hab := Nat.lt_of_mul_lt_mul_left hs
  have ha : 0<a := Nat.pos_of_mul_pos_left (show 0<g*a by rw [← ea];exact hx)
  rw [ea,eb,Nat.mul_assoc] at d1 d2
  have da := co.dvd_of_dvd_mul_left (Nat.dvd_of_mul_dvd_mul_left hg d1)
  have db := co.symm.dvd_of_dvd_mul_left (Nat.dvd_of_mul_dvd_mul_left hg d2)
  refine ⟨a,b,g,ha,hab,co,co.mul_dvd_of_dvd_of_dvd da db,ea,eb,?_⟩
  have hr := ratio n d k hn
  rw [ea,eb] at hr
  let A := 2*n+d
  let D := k*d
  apply Nat.le_of_mul_le_mul_left _ hg
  have e : A*(g*b) ≤ D*(g*b)+(A+D)*(g*a) := hr
  rw [show D*(g*b)+(A+D)*(g*a)=A*(g*a)+g*(D*(a+b)) by grind] at e
  change g*(A*(b-a)) ≤ g*(D*(a+b))
  rw [Nat.mul_sub_left_distrib,Nat.mul_sub_left_distrib,Nat.mul_left_comm g A b,Nat.mul_left_comm g A a]
  omega

theorem forbidden {n d k L : Nat} (hn : 0<n) (hd : 0<d) (hk : 0<k)
    (c : ∀ i, 0<i → i<k → i ∣ Nat.lcm d k)
    (w : Window n k L) (w' : Window (n+d) k L) : False := by
  have hc : Cover k d 1 := fun i hi hl => by rw [Nat.mul_one];exact c i hi hl
  obtain ⟨a,b,g,ha,hb,_,dv,_⟩ := reduced hn hd hk (by decide) hc w w'
  have := Nat.dvd_one.mp dv
  have := Nat.mul_le_mul_right b ha
  omega

theorem shift_bound {n d k F L : Nat} (hn : 0<n) (hd : 0<d)
    (hk : 0<k) (hf : 0<F) (c : Cover k d F)
    (w : Window n k L) (w' : Window (n+d) k L) :
    (2*n+d)^2 ≤ (k*d)^2 * (4*F+1) := by
  obtain ⟨a,b,g,ha,hab,_,dv,_,_,u⟩ := reduced hn hd hk hf c w w'
  have hs : (a+b)^2 ≤ (4*F+1)*(b-a)^2 := by
    have h := Nat.le_of_dvd hf dv
    have hh : 1≤(b-a)^2 := Nat.pow_pos (by omega)
    have hh' := Nat.mul_le_mul_left F hh
    rw [Nat.mul_one] at hh'
    have e : a+(b-a)=b := by omega
    rw [show (a+b)^2=4*(a*b)+(b-a)^2 by generalize b-a=z at e ⊢;grind,
        Nat.add_mul,Nat.one_mul,Nat.mul_assoc]
    omega
  let A := 2*n+d
  let D := k*d
  have t : A*(b-a)*(A*(b-a)) ≤ D^2*((4*F+1)*(b-a)^2) := Nat.le_trans (Nat.mul_le_mul u u) (by
    rw [show D*(a+b)*(D*(a+b))=D^2*((a+b)^2) by grind]
    exact Nat.mul_le_mul_left (D^2) hs)
  rw [show A*(b-a)*(A*(b-a))=A^2*(b-a)^2 by grind,← Nat.mul_assoc] at t
  exact Nat.le_of_mul_le_mul_right t (Nat.pow_pos (by omega))


#print axioms product_bound
#print axioms reduced
#print axioms forbidden
#print axioms shift_bound
end Reduced677
