/- In the notation of Erdos282 each step has g = 1.
The numerator increases after full reduction, for any prescribed duration. -/
namespace Climb282

def GreedyStep (p q p' q' : Nat) : Prop :=
  ∃ n g, n % 2 = 1 ∧ 1 ≤ n ∧ q ≤ p * n ∧ (n = 1 ∨ p * (n - 2) < q) ∧
    1 ≤ g ∧ (p * n - q) % g = 0 ∧ (q * n) % g = 0 ∧
    p' * g = p * n - q ∧ q' * g = q * n

def Climb : Nat → Nat → Nat → Prop
  | 0,p,q => p.Coprime q ∧ p < q ∧ q%2=1
  | r+1,p,q => p.Coprime q ∧ p < q ∧ q%2=1 ∧
      ∃ t, GreedyStep p q (p+1) t ∧ Climb r (p+1) t

def block : Nat → Nat → Nat
  | 0,p => 2*p
  | r+1,p => p*block r (p+1)

private theorem shape (r p : Nat) (hp : 2 ≤ p) :
    ∃ v, 1 ≤ v ∧ block r p=p*(2*v) := by
  induction r generalizing p with
  | zero => exact ⟨1, by decide, by rw [block]; grind⟩
  | succ r ih =>
    obtain ⟨v,hv,he⟩ := ih (p+1) (by omega)
    exact ⟨(p+1)*v,Nat.mul_pos (by omega) hv,by rw [block,he]; grind⟩

private theorem regular {p q r : Nat} (hp : 2 ≤ p) (hq : block r p ∣ q+1) :
    p.Coprime q ∧ q%2=1 := by
  obtain ⟨v,hv,he⟩ := shape r p hp
  obtain ⟨t,ht⟩ := hq
  rw [he,Nat.mul_assoc] at ht
  have hd : p ∣ q+1 := ⟨_,ht⟩
  have hg := Nat.dvd_trans (Nat.gcd_dvd_left p q) hd
  have h2 : q+1=2*(p*v*t) := by grind
  exact ⟨Nat.dvd_one.mp ((Nat.dvd_add_iff_right (Nat.gcd_dvd_right p q)).mpr hg), by omega⟩

theorem all_starts (p q r : Nat) (hp : 2 ≤ p) (hl : p < q)
    (hq : block r p ∣ q+1) : Climb r p q := by
  induction r generalizing p q with
  | zero =>
    have e := regular hp hq
    exact ⟨e.1,hl,e.2⟩
  | succ r ih =>
    have e := regular hp hq
    obtain ⟨t,ht⟩ := hq
    rw [block,Nat.mul_assoc] at ht
    let a := block r (p+1)*t
    have eq : q+1=p*a := ht
    have ha : 2 ≤ a := by
      by_cases he : a=0 ∨ a=1
      · rcases he with he|he <;> rw [he] at eq <;> simp at eq <;> omega
      · omega
    obtain ⟨v,hv,he⟩ := shape r (p+1) (by omega)
    have ha' : a=2*((p+1)*v*t) := by unfold a; rw [he]; grind
    refine ⟨e.1,hl,e.2,q*(a+1),?_,ih (p+1) _ (by omega) ?_ ?_⟩
    · refine ⟨a+1,1,by omega,by omega,?_,.inr ?_,by decide,Nat.mod_one _,Nat.mod_one _,?_,by simp⟩
      · rw [Nat.mul_add,Nat.mul_one]; omega
      · rw [show a+1-2=a-1 by omega,Nat.mul_sub_left_distrib,Nat.mul_one]; omega
      · rw [Nat.mul_add,Nat.mul_one,Nat.mul_one]; omega
    · have := Nat.mul_le_mul_left q (show 2 ≤ a+1 by omega)
      omega
    · refine ⟨t*(q+p),?_⟩
      change q*(a+1)+1=block r (p+1)*(t*(q+p))
      rw [← Nat.mul_assoc]
      change q*(a+1)+1=a*(q+p)
      grind

theorem arbitrary (p r B : Nat) (hp : 2 ≤ p) : ∃ q, B < q ∧ Climb r p q := by
  obtain ⟨v,hv,he⟩ := shape r p hp
  let u := block r p*(B+p+2)
  have hb : B+p+2 ≤ u := Nat.le_mul_of_pos_left _ (by rw [he]; exact Nat.mul_pos (by omega) (by omega))
  refine ⟨u-1,by omega,all_starts _ _ _ hp (by omega) ?_⟩
  rw [Nat.sub_add_cancel (show 1 ≤ u by omega)]
  exact Nat.dvd_mul_right _ _

#print axioms all_starts
#print axioms arbitrary
end Climb282
