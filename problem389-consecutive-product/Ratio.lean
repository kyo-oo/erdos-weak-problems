/- A finite product comparison for the adjacent blocks of Erdos389. -/
namespace Ratio389
def prodRange (n : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => (n + k) * prodRange n k

theorem pos {n : Nat} (hn : 0 < n) (k : Nat) : 0 < prodRange n k := by
  induction k with
  | zero => exact Nat.zero_lt_one
  | succ k ih => rw [prodRange]; exact Nat.mul_pos (by omega) ih

theorem strict {n d k : Nat} (hn : 0 < n) (hd : 0 < d) (hk : 0 < k) :
    prodRange n k < prodRange (n+d) k := by
  induction k with
  | zero => omega
  | succ k ih =>
    have hl : prodRange n k ≤ prodRange (n+d) k := by
      by_cases e : k=0
      · subst k; exact Nat.le_refl 1
      · exact Nat.le_of_lt (ih (by omega))
    rw [prodRange,prodRange]
    exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (by omega) (pos hn k))
      (Nat.mul_le_mul_left _ hl)

set_option maxHeartbeats 1200000 in
theorem ratio (n d k : Nat) (hn : 0 < n) :
    (2*n+d)*prodRange (n+d) k ≤
    k*d*prodRange (n+d) k + (2*n+d+k*d)*prodRange n k := by
  induction k with
  | zero => simp [prodRange]
  | succ k ih =>
    let A := 2*n+d
    let x := prodRange (n+d) k
    let y := prodRange n k
    let b := (n+k)*(A+(k+1)*d)
    have hb : 0 < b := Nat.mul_pos (by omega) (by unfold A; omega)
    change A*x ≤ k*d*x + (A+k*d)*y at ih
    have hmul := Nat.mul_le_mul_left b ih
    let C := A+k*d
    have hC : 0 < C := by unfold C A; omega
    rw [prodRange,prodRange]
    apply Nat.le_of_mul_le_mul_left _ hC
    change C*(A*((n+d+k)*x)) ≤ C*((k+1)*d*((n+d+k)*x)+(A+(k+1)*d)*((n+k)*y))
    have id : C*(A*((n+d+k)*x)) + b*(k*d*x + (A+k*d)*y) +
        d*(2*k*A+k*(k+1)*d^2)*x =
        C*((k+1)*d*((n+d+k)*x)+(A+(k+1)*d)*((n+k)*y)) + b*(A*x) := by
      unfold C b A
      grind
    omega

theorem adjacent_limit {n k : Nat} (hn : 0 < n) (hk : 0 < k)
    (h : prodRange n k ∣ prodRange (n+k) k) : 2*n+k ≤ 3*k*k := by
  have hs := strict hn hk hk
  have he := ratio n k k hn
  let x := prodRange n k
  let y := prodRange (n+k) k
  have h2 : 2*x ≤ y := by
    by_cases e : y < 2*x
    · have := Nat.eq_of_dvd_of_lt_two_mul (Nat.ne_of_gt (pos (show 0<n+k by omega) k)) h e
      unfold x y at *; omega
    · omega
  by_cases hc : 2*n+k ≤ k*k
  · rw [Nat.mul_assoc 3]; omega
  have h1 := Nat.mul_le_mul_left (2*n+k-k*k) h2
  rw [Nat.mul_sub_right_distrib,Nat.mul_sub_right_distrib] at h1
  have hu : (2*n+k)*y ≤ k*k*y+(2*n+k+k*k)*x := he
  apply Nat.le_of_mul_le_mul_right _ (pos hn k)
  change (2*n+k)*x ≤ 3*k*k*x
  rw [Nat.mul_assoc 3, Nat.mul_assoc 3]
  rw [show (2*n+k)*(2*x) = 2*((2*n+k)*x) by grind,show k*k*(2*x)=2*(k*k*x) by grind] at h1
  rw [Nat.add_mul (2*n+k)] at hu
  omega
#print axioms ratio
#print axioms adjacent_limit
end Ratio389
