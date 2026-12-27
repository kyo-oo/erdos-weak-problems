/- Simultaneous return for the power of two and a power of five.
All comparisons of sizes are done by cross multiplication. -/
namespace LongGap317
set_option maxHeartbeats 2200000

private theorem repeatFar (f : Nat → Nat) (A B : Nat) (h : ∀ i, f i < A) :
    ∃ i j, i+B<j ∧ f i=f j := by
  induction A generalizing f with
  | zero => have := h 0; omega
  | succ A ih =>
    by_cases e : ∃ i, f i=A
    · obtain ⟨u,hu⟩ := e
      by_cases he : ∃ j, u+B<j ∧ f j=A
      · obtain ⟨v,hv,h'⟩ := he
        exact ⟨u,v,hv,by omega⟩
      · let g := fun i => f (u+B+1+i)
        have hh (i : Nat) : g i < A := by
          have := h (u+B+1+i)
          have hn : g i ≠ A := fun q => he ⟨u+B+1+i,by omega,q⟩
          unfold g at *
          omega
        obtain ⟨i,j,hij,heq⟩ := ih g hh
        exact ⟨u+B+1+i,u+B+1+j,by omega,heq⟩
    · exact ih f (fun i => by
        have hn : f i ≠ A := fun q => e ⟨i,q⟩
        have := h i
        omega)

private theorem powerBracket (n : Nat) : ∃ b, 5^b ≤ 2^n ∧ 2^n < 5*5^b := by
  induction n with
  | zero => exact ⟨0,by decide,by decide⟩
  | succ n ih =>
    obtain ⟨b,h1,h2⟩ := ih
    rw [Nat.pow_succ]
    by_cases h : 2^n*2 < 5*5^b
    · exact ⟨b,by omega,h⟩
    · exact ⟨b+1,by rw [Nat.pow_succ]; omega,by rw [Nat.pow_succ]; omega⟩

private theorem band {x y u v c : Nat}
    (h : 10 ≤ c) (h1 : c*u ≤ 10*x) (h2 : 10*y < (c+1)*v)
    (hu : 0<u) (hv : 0<v) : 10*y*u < 11*x*v := by
  have a := Nat.mul_lt_mul_of_pos_right h2 hu
  have b := Nat.mul_le_mul_right v h1
  have g : u ≤ x := Nat.le_of_mul_le_mul_left
    (Nat.le_trans (Nat.mul_le_mul_right u h) h1) (by decide)
  have f := Nat.mul_le_mul_right v g
  rw [show (c+1)*v*u=c*u*v+u*v by grind] at a
  rw [Nat.mul_assoc 10 x v] at b
  rw [Nat.mul_assoc 11 x v]
  omega

theorem returnPair (M B : Nat) (hM : M%2=1) :
    ∃ a b, B<2^(a+1) ∧ M ∣ 4*2^(a+1)-1 ∧
      9*5^b < 8*2^(a+1) ∧ 8*2^(a+1) < 11*5^b := by
  let f := fun i => Classical.choose (powerBracket i)
  have hf (i) : 5^(f i) ≤ 2^i ∧ 2^i < 5*5^(f i) :=
    Classical.choose_spec (powerBracket i)
  let c := fun i => 10*2^i / 5^(f i)
  have hc (i) : 10 ≤ c i ∧ c i < 50 ∧
      c i*5^(f i) ≤ 10*2^i ∧ 10*2^i < (c i+1)*5^(f i) := by
    have h1 := hf i
    have hp : 0<5^(f i) := Nat.pow_pos (by decide)
    have e := Nat.div_add_mod (10*2^i) (5^(f i))
    have r := Nat.mod_lt (10*2^i) hp
    have he : c i*5^(f i)+(10*2^i)%5^(f i)=10*2^i := by rw [Nat.mul_comm]; exact e
    have h2 : 10 ≤ c i := by
      apply Classical.byContradiction
      intro hh
      have := Nat.mul_le_mul_right (5^(f i)) (show c i≤9 by omega)
      omega
    have h3 : c i < 50 := Nat.lt_of_mul_lt_mul_right (show c i*5^(f i)<50*5^(f i) by omega)
    rw [Nat.add_mul,Nat.one_mul]
    omega
  have hpos : 0<M := by omega
  let z := fun i => (2^i%M)*50+c i
  obtain ⟨i,j,hij,he⟩ := repeatFar z (M*50) (B+10) (fun i => by
    have := Nat.mod_lt (2^i) hpos
    have := hc i
    unfold z
    omega)
  obtain ⟨ci,_,li,ui⟩ := hc i
  obtain ⟨cj,_,lj,uj⟩ := hc j
  have h0 := hc i
  have h9 := hc j
  unfold z at he
  have ec : c i=c j := by omega
  have em : 2^i%M=2^j%M := by omega
  rw [← ec] at lj uj
  have p1 : 0<5^(f i) := Nat.pow_pos (by decide)
  have p2 : 0<5^(f j) := Nat.pow_pos (by decide)
  have hA := band ci li uj p1 p2
  have hB := band ci lj ui p2 p1
  let a := j-i-3
  have ha : j=i+(a+1+2) := by unfold a; omega
  have ha1 : B < 2^(a+1) := by
    have := Nat.lt_two_pow_self (n:=a+1)
    unfold a at *
    omega
  have hpow : 2^j=2^i*(4*2^(a+1)) := by
    rw [ha,Nat.pow_add,Nat.pow_add 2 (a+1),Nat.mul_comm (2^(a+1))]
  have hb : f i < f j := by
    by_cases h : f j ≤ f i
    · have := Nat.pow_le_pow_right (by decide : 0<5) h
      have hi := hf i
      have hj := hf j
      have h8 := Nat.mul_le_mul_left (2^i) (show 8 ≤ 4*2^(a+1) by
        rw [Nat.pow_succ]; have := Nat.two_pow_pos a; omega)
      omega
    · omega
  let b := f j-f i-1
  have hv : 5^(f j)=5^(f i)*(5*5^b) := by
    conv => lhs; rw [show f j=f i+(b+1) by unfold b; omega, Nat.pow_add,Nat.pow_succ,Nat.mul_comm (5^b)]
  have div : M ∣ 4*2^(a+1)-1 := by
    have co : Nat.Coprime 2 M := by rw [Nat.coprime_iff_gcd_eq_one,Nat.gcd_rec,hM]; decide
    have h1 := Nat.div_add_mod (2^i) M
    have h2 := Nat.div_add_mod (2^j) M
    apply (co.symm.pow_right i).dvd_of_dvd_mul_left
    rw [Nat.mul_sub_left_distrib,Nat.mul_one,← hpow]
    rw [show 2^j-2^i=M*(2^j/M)-M*(2^i/M) by omega]
    exact Nat.dvd_sub (Nat.dvd_mul_right _ _) (Nat.dvd_mul_right _ _)
  let d := 2^i*5^(f i)
  have hd : 0<d := Nat.mul_pos (Nat.two_pow_pos i) p1
  rw [hpow,hv] at hA hB
  have e1 : 40*2^(a+1)*d < 55*5^b*d := by
    unfold d
    rw [show 40*2^(a+1)*(2^i*5^(f i))=10*(2^i*(4*2^(a+1)))*5^(f i) by grind,
        show 55*5^b*(2^i*5^(f i))=11*2^i*(5^(f i)*(5*5^b)) by grind]
    exact hA
  have e2 : 50*5^b*d < 44*2^(a+1)*d := by
    unfold d
    rw [show 50*5^b*(2^i*5^(f i))=10*2^i*(5^(f i)*(5*5^b)) by grind,
        show 44*2^(a+1)*(2^i*5^(f i))=11*(2^i*(4*2^(a+1)))*5^(f i) by grind]
    exact hB
  have := Nat.lt_of_mul_lt_mul_right e1
  have := Nat.lt_of_mul_lt_mul_right e2
  exact ⟨a,b,ha1,div,by omega,by omega⟩

#print axioms returnPair
end LongGap317
