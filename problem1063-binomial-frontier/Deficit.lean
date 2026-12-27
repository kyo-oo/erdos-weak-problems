import Exempt
import Reduced
/- Deficits in the prime-power counts of a binomial block.
Here a is the left endpoint and k+1 the length. -/
namespace Deficit1063
open Exempt1063 Ratio389 Layers
set_option maxHeartbeats 2200000

def rowLoss (q a K : Nat) : Nat :=
  if q≤K ∧ hits q a K=K/q then 1 else 0

def loss (p a K : Nat) := sumTo (fun j => rowLoss (p^j) a K) K

theorem maximum (p a k : Nat) :
    ∃ r, r≤k ∧ ∀ i, i≤k → val p (a+i) ≤ val p (a+r) := by
  induction k with
  | zero =>
    exact ⟨0,by omega,fun i hi => by rw [show i=0 by omega];omega⟩
  | succ k ih =>
    obtain ⟨r,hr,h⟩ := ih
    by_cases e : val p (a+r) ≤ val p (a+(k+1))
    · refine ⟨k+1,by omega,fun i hi => ?_⟩
      by_cases f : i=k+1
      · rw [f];omega
      exact Nat.le_trans (h i (by omega)) e
    refine ⟨r,by omega,fun i hi => ?_⟩
    by_cases f : i=k+1
    · rw [f];omega
    exact h i (by omega)

theorem fac_eq (K : Nat) : fac K=prodRange 1 K := by
  induction K with
  | zero => rfl
  | succ K ih =>
    rw [fac,prodRange,ih,Nat.add_comm 1 K,Nat.mul_comm]

theorem bin_pos {a K C : Nat} (ha : 0<a) (hc : prodRange a K=fac K*C) : 0<C := by
  have := pos ha K
  rw [hc] at this
  exact Nat.pos_of_mul_pos_left this

private theorem single {p a k r j : Nat} (hp : Prime p) (ha : 0<a) (hj : 0<j)
    (hr : r≤k) (h : ∀ i, i≤k → val p (a+i)≤val p (a+r)) :
    hits (p^j) a (k+1)+rowLoss (p^j) a (k+1) =
      hits (p^j) 1 (k+1)+(if j≤val p (a+r) then 1 else 0) := by
  let q := p^j
  have hq : 1<q := high hp hj
  have hp0 : 0<q := by omega
  have atR : 0<hits q a (k+1) ↔ j≤val p (a+r) := by
    rw [occurs]
    constructor
    · rintro ⟨i,hi,d⟩
      exact Nat.le_trans ((power hp (by omega : 0<a+i)).mp d) (h i (by omega))
    · exact fun d => ⟨r,by omega,(power hp (by omega)).mpr d⟩
  have base : hits q 1 (k+1)=(k+1)/q := by
    have g := floor_count hq 0 (k+1)
    simpa using g
  have count : hits q a (k+1)=(k+1)/q ∨ hits q a (k+1)=(k+1)/q+1 := by
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a≠0)
    rw [formula hq]; split <;> omega
  change hits q a (k+1)+rowLoss q a (k+1)=hits q 1 (k+1)+_
  rw [base]
  unfold rowLoss
  by_cases le : q≤k+1
  · have d : 0<(k+1)/q := Nat.div_pos le hp0
    have hj' := atR.mp (by omega)
    rw [if_pos hj']
    split <;> omega
  · rw [Nat.div_eq_of_lt (by omega : k+1<q)] at count ⊢
    rw [if_neg (by omega : ¬(q≤k+1 ∧ hits q a (k+1)=0))]
    split <;> omega

theorem length_power {p K j : Nat} (hp : Prime p) (hj : K<j) : K<p^j := by
  have h (n : Nat) : n<p^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      have := Nat.mul_le_mul_left (p^n) hp.1
      rw [Nat.pow_succ]; omega
  exact Nat.lt_trans hj (h _)

theorem balance {p a k r C : Nat} (hp : Prime p) (ha : 0<a)
    (hc : prodRange a (k+1)=fac (k+1)*C)
    (hr : r≤k) (h : ∀ i, i≤k → val p (a+i)≤val p (a+r)) :
    val p C + loss p a (k+1) = val p (a+r) := by
  let K := k+1
  let e := a+K
  have hpC := bin_pos ha hc
  have hr' : val p (a+r) ≤ e := by
    have := Reduced677.depth hp (by omega : 0<a+r)
    unfold e K;omega
  have sum (b : Nat) :
      sumTo (fun j => hits (p^j) a K) b + sumTo (fun j => rowLoss (p^j) a K) b =
      sumTo (fun j => hits (p^j) 1 K) b + sumTo (fun j => if j≤val p (a+r) then 1 else 0) b := by
    induction b with
    | zero => rfl
    | succ b ih =>
      simp only [sumTo]
      have u := single (j:=b+1) hp ha (by omega) hr h
      unfold K at *
      omega
  have cut (b : Nat) (hb : K≤b) :
      sumTo (fun j => rowLoss (p^j) a K) b=loss p a K := by
    induction b with
    | zero => unfold K at hb;omega
    | succ b ih =>
      by_cases e' : K=b+1
      · unfold loss; rw [e']
      rw [sumTo,ih (by omega)]
      have g := length_power hp (show K<b+1 by omega)
      rw [rowLoss,if_neg (by omega : ¬ (p^(b+1)≤K ∧ hits (p^(b+1)) a K=K/p^(b+1))),Nat.add_zero]
  have f := sum e
  rw [cut e (by unfold e;omega),count_prefix _ _ hr',
      ← product_layers hp ha K e (fun i hi => by
        have := Reduced677.depth hp (by omega : 0<a+i); unfold e; omega),
      ← product_layers hp (by decide : 0<1) K e (fun i hi => by
        have := Reduced677.depth hp (by omega : 0<1+i); unfold e; omega)] at f
  rw [fac_eq] at hc
  change prodRange a K=prodRange 1 K*C at hc
  rw [hc,vmul hp (pos (by decide) K) hpC] at f
  unfold K at *
  omega

#print axioms balance
end Deficit1063
