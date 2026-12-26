import Power
/- The descending block in Erdos396 is transported from a factorial
square witness. The concrete k=4 check below does not assume a square
witness at the same index. -/
namespace Transport396
open Deep727
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

def ascent (a : Nat) : Nat → Nat
 | 0 => 1
 | k+1 => ascent a k * (a+(k+1))

def central (n : Nat) := fact (2*n)/(fact n)^2

theorem pos (a : Nat) : 0<fact a := by
  induction a with
  | zero => exact Nat.zero_lt_one
  | succ a ih => rw [fact]; exact Nat.mul_pos ih (by omega)

theorem transfer {n k : Nat} (h : fact (n+k)^2 ∣ fact (2*n)) :
    (2^k * ascent n k) ∣ central (n+k) := by
  have aux (i : Nat) : (fact (n+k)^2)*(2^i*ascent n i) ∣ fact (2*(n+i)) := by
    induction i with
    | zero => simpa [ascent] using h
    | succ i ih =>
      rw [show 2*(n+(i+1))=2*(n+i)+1+1 by omega, fact,fact]
      rw [ascent,Nat.pow_succ 2 i]
      rw [show fact (n+k)^2*(2^i*2*(ascent n i*(n+(i+1)))) =
         fact (n+k)^2*(2^i*ascent n i)*(2*(n+i)+1+1) by grind]
      exact Nat.mul_dvd_mul_right (Nat.dvd_mul_right_of_dvd ih _) _
  exact Nat.dvd_div_of_mul_dvd (aux k)


theorem via_interval (n D : Nat) (hn : n≤65536)
    (test : pieces 11 0 n * D ∣ pieces 11 n (2*n)) :
    D ∣ central n := by
  unfold central
  apply Nat.dvd_div_of_mul_dvd
  have he := piece_ok 11 0 n (by omega) (by omega)
  rw [fact,Nat.one_mul] at he
  rw [he] at test
  rw [← piece_ok 11 n (2*n) (by omega) (by omega),Nat.pow_two, Nat.mul_assoc]
  exact Nat.mul_dvd_mul_left _ test

theorem four : (45153*45152*45151*45150*45149 : Nat) ∣ central 45153 :=
  via_interval 45153 _ (by decide) (by decide +kernel)
#print axioms transfer
#print axioms four
end Transport396
