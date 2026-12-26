/- The binary interval split from FI_Base, evaluated over Nat.
The first two witnesses cross the k=3 frontier of the original file. -/
namespace Deep727
set_option maxHeartbeats 32000000
set_option maxRecDepth 65536
def fact : Nat → Nat
 | 0 => 1
 | n+1 => fact n*(n+1)

def tree : Nat → Nat → Nat → Nat
 | 0, a, b => if a < b then b else 1
 | j+1,a,b =>
    if b ≤ a+1 then (if a < b then b else 1)
    else tree j a ((a+b)/2) * tree j ((a+b)/2) b

theorem correct (j a b : Nat) (h : a≤b) (h' : b≤a+2^j) :
    fact a * tree j a b = fact b := by
  have base (a b : Nat) (h : a≤b) (hh : b≤a+1) : fact a * (if a<b then b else 1) = fact b := by
    by_cases e : b=a
    · subst b; simp
    · rw [show b=a+1 by omega, if_pos (by omega)] <;> rfl
  induction j generalizing a b with
  | zero => exact base a b h (by simp at h'; omega)
  | succ j ih =>
    rw [tree]
    split
    · exact base a b h (by omega)
    · rw [Nat.pow_succ] at h'
      rw [← Nat.mul_assoc,ih a ((a+b)/2) (by omega) (by omega)]
      exact ih ((a+b)/2) b (by omega) (by omega)


def leaf (a : Nat) : Nat := (a+1)*(a+2)*(a+3)*(a+4)*(a+5)*(a+6)*(a+7)*(a+8)*(a+9)*(a+10)*(a+11)*(a+12)*(a+13)*(a+14)*(a+15)*(a+16)*(a+17)*(a+18)*(a+19)*(a+20)*(a+21)*(a+22)*(a+23)*(a+24)*(a+25)*(a+26)*(a+27)*(a+28)*(a+29)*(a+30)*(a+31)*(a+32)

theorem leaf_ok (a : Nat) : fact a * leaf a = fact (a+32) := by
  change fact a * ((a+1)*(a+2)*(a+3)*(a+4)*(a+5)*(a+6)*(a+7)*(a+8)*(a+9)*(a+10)*(a+11)*(a+12)*(a+13)*(a+14)*(a+15)*(a+16)*(a+17)*(a+18)*(a+19)*(a+20)*(a+21)*(a+22)*(a+23)*(a+24)*(a+25)*(a+26)*(a+27)*(a+28)*(a+29)*(a+30)*(a+31)*(a+32)) = fact a * (a+1)*(a+2)*(a+3)*(a+4)*(a+5)*(a+6)*(a+7)*(a+8)*(a+9)*(a+10)*(a+11)*(a+12)*(a+13)*(a+14)*(a+15)*(a+16)*(a+17)*(a+18)*(a+19)*(a+20)*(a+21)*(a+22)*(a+23)*(a+24)*(a+25)*(a+26)*(a+27)*(a+28)*(a+29)*(a+30)*(a+31)*(a+32)
  simp only [Nat.mul_assoc]

def pieces : Nat → Nat → Nat → Nat
  | 0,a,b => if b=a+32 then leaf a else tree 5 a b
  | j+1,a,b =>
    if b ≤ a+32*2^j then pieces j a b
    else pieces j a (a+32*2^j) * pieces j (a+32*2^j) b

theorem piece_ok (j a b : Nat) (h : a≤b) (h' : b≤a+32*2^j) :
    fact a * pieces j a b = fact b := by
  induction j generalizing a b with
  | zero =>
    rw [pieces]
    split
    · rename_i e; rw [e]; exact leaf_ok a
    · exact correct 5 a b h (by omega)
  | succ j ih =>
    rw [pieces]
    split
    · exact ih a b h (by omega)
    · rw [Nat.pow_succ] at h'
      rw [← Nat.mul_assoc,ih a (a+32*2^j) (by omega) (by omega)]
      exact ih _ _ (by omega) (by omega)

theorem fast (n : Nat) (h : n ≤ 524288) : fact n=pieces 14 0 n := by
  have hh := piece_ok 14 0 n (by omega) (by omega)
  rw [fact,Nat.one_mul] at hh
  exact hh.symm

theorem three : fact (3475+3)^2 ∣ fact (2*3475) := by
  rw [fast (3475+3) (by decide),fast (2*3475) (by decide)]
  decide +kernel
theorem four : fact (8174+4)^2 ∣ fact (2*8174) := by
  rw [fast (8174+4) (by decide),fast (2*8174) (by decide)]
  decide +kernel
#print axioms three
#print axioms four

end Deep727
