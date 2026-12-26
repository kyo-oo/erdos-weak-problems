import Ratio
/- Numbering starts at zero from the left. C is the binomial coefficient
specified by (k+1)! C = a(a+1)...(a+k). The product divisibility
lemma is the one proved in Separation677. -/
namespace Exempt1063
open Ratio389
def fac : Nat → Nat
  | 0 => 1
  | k+1 => fac k*(k+1)
private theorem peel (n k : Nat) : prodRange n (k+1) = n * prodRange (n+1) k := by
  induction k with
  | zero => simp [prodRange]
  | succ k ih =>
    rw [prodRange,ih,prodRange]
    grind

private theorem scale (n k L : Nat) (h : ∀ i, i < k+1 → n+i ∣ L) :
    prodRange n (k+1) ∣ fac k*L := by
  induction k generalizing n with
  | zero => simpa [prodRange,fac] using h 0 (by omega)
  | succ k ih =>
    have hl := ih n (fun i hi => h i (by omega))
    have hr := ih (n+1) (by intro i hi; rw [Nat.add_assoc]; exact h _ (by omega))
    have h1 : prodRange n (k+2) ∣ (n+(k+1))*(fac k*L) := by
      rw [prodRange]; exact Nat.mul_dvd_mul_left _ hl
    have h2 : prodRange n (k+2) ∣ n*(fac k*L) := by
      rw [peel]; exact Nat.mul_dvd_mul_left _ hr
    rw [Nat.add_mul] at h1
    rw [fac,show fac k*(k+1)*L=(k+1)*(fac k*L) by grind]
    exact (Nat.dvd_add_iff_right h2).mpr h1


private theorem fp (k : Nat) : 0 < fac k := by
  induction k with
  | zero => exact Nat.zero_lt_one
  | succ k ih => rw [fac]; exact Nat.mul_pos ih (by omega)

def Witness (a k j C : Nat) := 0<a ∧ j≤k ∧
  prodRange a (k+1) = fac (k+1)*C ∧
  ∀ i, i ≤ k → i ≠ j → a+i ∣ C

theorem lock {a k j C d : Nat} (h : Witness a k j C)
    (hd : d ∣ a+j) (hc : d ∣ C) : (k+1)*d ∣ a+j := by
  obtain ⟨ha,hj,he,h⟩ := h
  obtain ⟨r,hr⟩ := hd
  have hC : 0<C := by
    have hh := pos ha (k+1)
    rw [he] at hh
    exact Nat.pos_of_mul_pos_left hh
  have hall : ∀ i, i<k+1 → a+i ∣ r*C := by
    intro i hi
    by_cases e : i=j
    · rw [e,hr,Nat.mul_comm d]
      exact Nat.mul_dvd_mul_left r hc
    · exact Nat.dvd_mul_left_of_dvd (h i (by omega) e) r
  have hh := scale a k (r*C) hall
  rw [he,fac, Nat.mul_assoc] at hh
  have d1 := Nat.dvd_of_mul_dvd_mul_left (fp k) hh
  have d2 := Nat.dvd_of_mul_dvd_mul_right hC d1
  rw [hr,Nat.mul_comm (k+1)]
  exact Nat.mul_dvd_mul_left d d2

private theorem neighbor {a k j C d : Nat} (h : Witness a k j C)
    (hd : 0<d) (hr : d ≤ max j (k-j)) (hx : d ∣ a+j) : d ∣ C := by
  obtain ⟨ha,hj,he,h⟩ := h
  by_cases e : d ≤ j
  · have hh : d ∣ a+(j-d) := by rw [show a+(j-d)=a+j-d by omega]; exact Nat.dvd_sub hx (Nat.dvd_refl _)
    exact Nat.dvd_trans hh (h (j-d) (by omega) (by omega))
  · have hh : d ∣ a+(j+d) := by rw [← Nat.add_assoc]; exact Nat.dvd_add hx (Nat.dvd_refl _)
    exact Nat.dvd_trans hh (h (j+d) (by omega) (by omega))

theorem saturation {a k j C : Nat} (h : Witness a k j C) (r d : Nat)
    (hd : 0<d) (hr : d ≤ max j (k-j)) (hp : d ∣ (k+1)^r) :
    (k+1)*d ∣ a+j := by
  induction r generalizing d with
  | zero =>
    rw [Nat.pow_zero] at hp
    rw [Nat.dvd_one.mp hp]
    exact lock h (Nat.one_dvd _) (Nat.one_dvd _)
  | succ r ih =>
    let g := Nat.gcd d ((k+1)^r)
    have gd : g ∣ d := Nat.gcd_dvd_left _ _
    have gg : 0 < g := by
      by_cases e : g=0
      · rw [e] at gd; simp at gd; omega
      · omega
    have hx := ih g gg (Nat.le_trans (Nat.le_of_dvd hd gd) hr) (Nat.gcd_dvd_right _ _)
    rw [Nat.pow_succ,← Nat.dvd_gcd_mul_iff_dvd_mul,Nat.mul_comm] at hp
    have de : d ∣ a+j := Nat.dvd_trans hp hx
    exact lock h de (neighbor h hd hr de)

theorem forced_power {a k j C p m : Nat} (h : Witness a k j C)
    (hp : p ∣ k+1) (hpos : 0<p) (hl : 2*p^m ≤ k+1) :
    (k+1)*p^m ∣ a+j := by
  have hj := h.2.1
  apply saturation h m _ (Nat.pow_pos hpos) (by omega)
  clear hl
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.pow_succ,Nat.pow_succ]
    exact Nat.mul_dvd_mul ih hp
#print axioms lock
#print axioms saturation
#print axioms forced_power
end Exempt1063
