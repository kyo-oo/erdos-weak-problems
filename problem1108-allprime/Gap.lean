/- Transfer the repository's isolated minimum to the difference of two
odd powers. Terms common to both sides may be arbitrarily low. -/
namespace Gap1108
def fact : Nat → Nat
  | 0 => 1
  | n+1 => fact n * (n+1)
def sumFacts : List Nat → Nat
  | [] => 0
  | i::s => fact i + sumFacts s

private theorem square (x : Nat) (h : x%2=1) : ∃ c, x^2=1+8*c := by
  have e : x = 4*(x/4)+1 ∨ x = 4*(x/4)+3 := by omega
  rcases e with e|e
  · exact ⟨2*(x/4)^2+x/4,by rw [show x^2=(4*(x/4)+1)^2 from congrArg (·^2) e]; grind⟩
  · exact ⟨2*(x/4)^2+3*(x/4)+1,by rw [show x^2=(4*(x/4)+3)^2 from congrArg (·^2) e]; grind⟩

private theorem lift (x r : Nat) (h : x%2=1) :
    ∃ c, x^(2^(r+1)) = 1+2^(r+3)*c := by
  induction r with
  | zero => exact square x h
  | succ r ih =>
    obtain ⟨c,hc⟩ := ih
    rw [Nat.pow_succ 2 (r+1),Nat.pow_mul,hc,Nat.pow_succ 2 (r+3)]
    refine ⟨c+2^(r+2)*c*c, ?_⟩
    rw [Nat.pow_succ 2 (r+2)]
    grind

private theorem tail (u : Nat) (s : List Nat) (hs : ∀ i ∈ s, u+2 ≤ i) :
    2*fact u ∣ sumFacts s := by
  induction s with
  | nil => exact Nat.dvd_zero _
  | cons i s ih =>
    rw [sumFacts]
    apply Nat.dvd_add _ (ih (by intro j hj; exact hs _ (by simp [hj])))
    have hi := hs i (by simp)
    clear hs
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hi
    clear hi
    induction j with
    | zero =>
      have e : 2 ∣ (u+1)*(u+2) := by
        by_cases h : 2 ∣ u+1
        · exact Nat.dvd_trans h (Nat.dvd_mul_right _ _)
        · have hh : 2 ∣ u+2 := by omega
          exact Nat.dvd_trans hh (Nat.dvd_mul_left _ _)
      rw [fact,fact,Nat.mul_assoc,Nat.mul_comm 2]
      exact Nat.mul_dvd_mul_left _ e
    | succ i ih => exact Nat.dvd_trans ih (Nat.dvd_mul_right _ _)

theorem separation (x y r u C : Nat) (s t : List Nat)
    (hx : x%2=1) (hy : y%2=1)
    (hs : ∀ i ∈ s, u+2 ≤ i) (ht : ∀ i ∈ t, u+2 ≤ i)
    (ha : x^(2^(r+1))=C+fact u+sumFacts s)
    (hb : y^(2^(r+1))=C+sumFacts t) :
    2^(r+3) ∣ fact u := by
  obtain ⟨a,ha'⟩ := lift x r hx
  obtain ⟨b,hb'⟩ := lift y r hy
  obtain ⟨c,hc⟩ := tail u s hs
  obtain ⟨d,hd⟩ := tail u t ht
  have aux (m v w A B : Nat) (he : m*(1+2*v)+2^(r+3)*B = m*(2*w)+2^(r+3)*A)
      (hle : 2*w ≤ 1+2*v) : 2^(r+3) ∣ m := by
    have h' : 2^(r+3) ∣ m*(1+2*v-2*w) := by
      rw [Nat.mul_sub_left_distrib, show m*(1+2*v)-m*(2*w)=2^(r+3)*A-2^(r+3)*B by omega]
      exact Nat.dvd_sub (Nat.dvd_mul_right _ _) (Nat.dvd_mul_right _ _)
    have co : Nat.Coprime 2 (1+2*v-2*w) := by
      rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_rec,show (1+2*v-2*w)%2=1 by omega]
      decide
    exact (co.pow_left _).dvd_of_dvd_mul_right h'
  by_cases e : 2*d ≤ 1+2*c
  · apply aux (fact u) c d a b _ e
    grind
  · apply aux (fact u) (d-1) c b a _ (by omega)
    have hv : 1+2*(d-1)+1=2*d := by omega
    have he : fact u*(1+2*(d-1))+fact u=fact u*(2*d) := by rw [← hv]; grind
    grind
#print axioms separation
end Gap1108
