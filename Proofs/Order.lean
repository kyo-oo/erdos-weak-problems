import Proofs.Mahler

namespace Nine.Mahler
set_option maxHeartbeats 1000000

/-- Integer part at time zero, with the strict half-window. -/
def Starts (x : Cut) (a : Nat) := x.ge (L a 0) ∧ x.lt (U a 0)

/-- A rational separator for the two fractional parts. -/
def Before (x : Cut) (a : Nat) (y : Cut) (b : Nat) :=
  ∃ r : Rat, x.lt ((a : Rat) + r) ∧ y.ge ((b : Rat) + r)

theorem before_asymm {x y a b} (h : Before x a y b) : ¬ Before y b x a := by
  obtain ⟨r,hr,gr⟩ := h
  rintro ⟨s,hs,gs⟩
  have := order gs hr
  have := order gr hs
  grind

theorem shift_next (a t : Nat) : next (a+2*t) = next a + 3*t := by
  unfold next
  omega

theorem shift_trace (a k t : Nat) :
    trace (a+2^k*t) k = trace a k + 3^k*t := by
  induction k generalizing t with
  | zero => simp [trace]
  | succ k ih =>
    rw [Nat.pow_succ, Nat.mul_assoc, trace, ih, trace, Nat.pow_succ,
      show 3^k*(2*t)=2*(3^k*t) by grind,shift_next]
    grind

theorem dyadic_gap (g : Nat) (p : 0 < g) :
    ∃ k d : Nat, g = 2^k*(2*d+1) := by
  induction g using Nat.strongRecOn with
  | ind g ih =>
    by_cases h : g%2=0
    · obtain ⟨k,d,hd⟩ := ih (g/2) (by omega) (by omega)
      exact ⟨k+1,d,by rw [Nat.pow_succ, Nat.mul_comm (2^k), Nat.mul_assoc, ← hd]; omega⟩
    exact ⟨0,g/2,by simp; omega⟩

theorem flip (a k d : Nat) :
    trace (a+2^k*(2*d+1)) k % 2 = 1 - trace a k % 2 := by
  have odd : 3^k%2=1 := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Nat.pow_succ,Nat.mul_mod,ih]
  rw [shift_trace,Nat.add_mod,Nat.mul_mod,odd,show (2*d+1)%2=1 by omega]
  omega

def splitAtSeed (a k : Nat) : Rat := lo a k + w k / 3 - (a : Rat)

theorem shared_split (a k t : Nat) :
    splitAtSeed (a+2^k*t) k = splitAtSeed a k := by
  unfold splitAtSeed lo L
  rw [shift_trace]
  simp only [Rat.natCast_add,Rat.natCast_mul,Rat.natCast_pow,Rat.natCast_ofNat]
  rw [Rat.mul_add,← Rat.mul_assoc,powerScale]
  grind

theorem split_rule {x : Cut} {a : Nat} (hx : Windows x) (ha : Starts x a) (k : Nat) :
    (trace a k%2=0 → x.lt ((a : Rat) + splitAtSeed a k)) ∧
    (trace a k%2=1 → x.ge ((a : Rat) + splitAtSeed a k)) := by
  obtain ⟨l,u⟩ := follow hx ha (k+1)
  constructor
  · intro e
    have d : 2 * next (trace a k) = 3 * trace a k := by unfold next; omega
    have t := congrArg (fun i : Nat => w k * (i : Rat)) d
    simp only [Rat.natCast_mul,Rat.natCast_ofNat] at t
    have eq : (a : Rat) + splitAtSeed a k = hi a (k+1) := by
      unfold splitAtSeed hi U lo L
      rw [ws,trace]
      grind
    exact eq.symm ▸ u
  · intro e
    have d : 2 * next (trace a k) = 3 * trace a k + 1 := by unfold next; omega
    have t := congrArg (fun i : Nat => w k * (i : Rat)) d
    simp only [Rat.natCast_mul,Rat.natCast_add,Rat.natCast_ofNat] at t
    have eq : (a : Rat) + splitAtSeed a k = lo a (k+1) := by
      unfold splitAtSeed lo L
      rw [ws,trace]
      grind
    exact eq.symm ▸ l

theorem fractional_order {x y : Cut} {a b : Nat}
    (hx : Windows x) (hy : Windows y) (ha : Starts x a) (hb : Starts y b)
    (ab : a < b) :
    ∃ k d : Nat, b = a + 2^k*(2*d+1) ∧
      (Before x a y b ↔ trace a k%2=0) ∧ (Before y b x a ↔ trace a k%2=1) := by
  obtain ⟨k,d,hd⟩ := dyadic_gap (b-a) (by omega)
  have e : b = a + 2^k*(2*d+1) := by omega
  refine ⟨k,d,e,?_⟩
  have f : trace b k%2 = 1 - trace a k%2 := e.symm ▸ flip a k d
  have X := split_rule hx ha k
  have Y := split_rule hy hb k
  have s : splitAtSeed b k = splitAtSeed a k := by rw [e,shared_split]
  rw [s] at Y
  by_cases p : trace a k%2=0
  · have h : Before x a y b := ⟨_, X.1 p, Y.2 (by omega)⟩
    exact ⟨iff_of_true h p,iff_of_false (before_asymm h) (by omega)⟩
  have h : Before y b x a := ⟨_, Y.1 (by omega), X.2 (by omega)⟩
  exact ⟨iff_of_false (before_asymm h) p,iff_of_true h (by omega)⟩

#print axioms fractional_order
end Nine.Mahler
