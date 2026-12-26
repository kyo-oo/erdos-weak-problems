import Power
namespace Deep727
set_option maxHeartbeats 32000000
set_option maxRecDepth 65536
theorem sliced (n k : Nat) (h : k≤n) (hu : n+k ≤ 262144)
    (check : pieces 13 0 (n+k) ∣ pieces 13 (n+k) (2*n)) :
    fact (n+k)^2 ∣ fact (2*n) := by
  have eq := piece_ok 13 0 (n+k) (by omega) (by omega)
  rw [fact,Nat.one_mul] at eq
  rw [eq] at check
  rw [Nat.pow_two,← piece_ok 13 (n+k) (2*n) (by omega) (by omega)]
  exact Nat.mul_dvd_mul_left _ check
theorem five : fact (252965+5)^2 ∣ fact (2*252965) :=
  sliced 252965 5 (by decide) (by decide) (by decide +kernel)
#print axioms five
end Deep727
