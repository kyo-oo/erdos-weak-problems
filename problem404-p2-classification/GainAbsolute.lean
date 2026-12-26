import GainKernel
namespace Gain404

theorem next_factorial (a : Nat) :
    v2 (fact (a+1)) = v2 (a+1) + v2 (fact a) := by
  rw [fact]
  exact v2_mul _ _ _ (Nat.le_refl _) (by omega) (fact_pos a)

theorem odd_tail (a : Nat) :
    v2 (fact (2*a+1)) = v2 (fact (2*a)) := by
  rw [next_factorial,v2_odd _ (by omega),Nat.zero_add]

theorem halve (a : Nat) :
    v2 (fact (2*a)) = a + v2 (fact a) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [show 2*(a+1) = 2*a+1+1 by omega, next_factorial, odd_tail, ih, next_factorial,
        v2_even_pos (2*a+1+1) (by omega) (by omega),
        show (2*a+1+1)/2 = a+1 by omega]
    omega

def baseCount : Nat → Nat → Nat
  | 0,_ => 0
  | f+1,n => n/2+baseCount f (n/2)

theorem base_exact (f n : Nat) (h : n < 2^f) :
    v2 (fact n) = baseCount f n := by
  induction f generalizing n with
  | zero =>
    have : n=0 := by simp at h; omega
    rw [this]
    exact v2_odd 1 (by decide)
  | succ f ih =>
    rw [Nat.pow_succ] at h
    have step : v2 (fact n) = n/2 + v2 (fact (n/2)) := by
      have w := halve (n/2)
      have t := odd_tail (n/2)
      rcases show 2*(n/2)=n ∨ 2*(n/2)+1=n by omega with e|e
      · exact (congrArg (fun x => v2 (fact x)) e.symm).trans w
      · exact (congrArg (fun x => v2 (fact x)) e.symm).trans (t.trans w)
    rw [step, ih (n/2) (by omega),baseCount]

/-- A direct theorem in actual factorials, with absolute exponent K. -/
def MaximumAt (a K : Nat) : Prop :=
  (∃ B, Above a B ∧ v2 (fact a + (B.map fact).sum) = K) ∧
  (∀ B, Above a B → v2 (fact a + (B.map fact).sum) ≤ K)

theorem point (a g K : Nat) (ha : a < 2^(g+1))
    (e : baseCount (g+1) a + g = K)
    (law : ∀ b, b % 2^(g+1) = a → ExactGain b g) : MaximumAt a K := by
  rw [← e, ← base_exact _ _ ha]
  exact sound_maximum (law _ (Nat.mod_eq_of_lt ha))

end Gain404
