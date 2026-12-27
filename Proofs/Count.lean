import Proofs.Order

namespace Nine.Mahler
set_option maxHeartbeats 1000000

def left (t : Rat) : Rat := if 3*t ≤ 2 then 3*t/2 else 1
def right (t : Rat) : Rat := if 3*t ≤ 2 then 0 else 3*t/2-1
def live (t : Rat) : Rat := if 0<t then 1 else 0

theorem mass (t : Rat) :
    left t + right t = 3/2*t := by
  unfold left right
  split <;> grind

theorem cost (t : Rat) (p : 0 ≤ t) :
    live (left t) + live (right t) ≤ live t + 3/2*t := by
  unfold live left right
  split <;> split <;> grind

def height (a : Nat) : Nat → Rat
  | 0 => 1
  | k+1 => if trace a k % 2 = 0 then left (height a k) else right (height a k)

theorem height_nonneg (a k : Nat) : 0 ≤ height a k := by
  induction k with
  | zero => simp [height];grind
  | succ k ih =>
    rw [height]
    unfold left right
    split <;> split <;> grind

theorem period (a k t : Nat) : height (a+2^k*t) k = height a k := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih =>
    simp only [height]
    rw [Nat.pow_succ,Nat.mul_assoc,ih,shift_trace]
    have p : (trace a k + 3^k*(2*t))%2=trace a k%2 := by
      rw [show 3^k*(2*t)=2*(3^k*t) by grind]
      omega
    rw [p]

theorem pair (a k : Nat) :
    let t := height a k
    let l := height a (k+1)
    let r := height (a+2^k) (k+1)
    l+r = 3/2*t ∧ live l+live r ≤ live t+3/2*t := by
  have f := flip a k 0
  have g := period a k 1
  simp only [Nat.mul_zero,Nat.zero_add,Nat.mul_one] at f g
  have u := mass (height a k)
  have v := cost _ (height_nonneg a k)
  dsimp only
  simp only [height,g,f]
  split <;> split <;> grind

theorem Cut.raise {x : Cut} {s t : Rat} (u : x.lt s) (st : s≤t) : x.lt t := by
  obtain ⟨p,h,e⟩ := u
  exact ⟨p,by grind,e⟩

theorem reachable {x : Cut} {a : Nat} (hx : Windows x) (ha : Starts x a) (k : Nat) :
    x.lt (lo a k + w k * height a k / 2) := by
  induction k with
  | zero =>
    have u := (follow hx ha 0).2
    simp only [hi,U,lo,height,Rat.mul_one] at *
    exact u
  | succ k ih =>
    have u := (follow hx ha (k+1)).2
    have p := wp k
    rw [height]
    split
    next e =>
      have d : 2 * next (trace a k) = 3 * trace a k := by unfold next; omega
      have t := congrArg (fun i : Nat => w k * (i : Rat)) d
      simp only [Rat.natCast_mul,Rat.natCast_ofNat] at t
      unfold left
      split
      · apply Cut.raise ih
        unfold lo L
        rw [ws,trace]
        grind
      · rw [Rat.mul_one];exact u
    next e =>
      have d : 2 * next (trace a k) = 3 * trace a k + 1 := by unfold next; omega
      have t := congrArg (fun i : Nat => w k * (i : Rat)) d
      simp only [Rat.natCast_mul,Rat.natCast_add,Rat.natCast_ofNat] at t
      apply Cut.raise ih
      unfold lo L right
      rw [ws,trace]
      split
      next h =>
        have b := Rat.mul_le_mul_of_nonneg_left h (show 0≤w k by grind)
        grind
      next => grind

theorem survives {x : Cut} {a : Nat} (hx : Windows x) (ha : Starts x a) (k : Nat) :
    0 < height a k := by
  have r := order (follow hx ha k).1 (reachable hx ha k)
  exact Rat.lt_of_mul_lt_mul_left (by rw [Rat.mul_zero];grind)
    (show 0 ≤ w k by have := wp k;grind)

def total (a : Nat) (f : Nat → Rat) : Nat → Rat
  | 0 => 0
  | n+1 => total a f n + f (a+n)

theorem halves (a m n : Nat) (f : Nat → Rat) :
    total a f (m+n) = total a f m + total (a+m) f n := by
  induction n with
  | zero => simp [total] <;> grind
  | succ n ih => rw [← Nat.add_assoc]; simp only [total,ih,Nat.add_assoc a,Rat.add_assoc]

def weight (a n k : Nat) := total a (fun i => height i k) n
def survivors (a n k : Nat) := total a (fun i => live (height i k)) n

theorem sums (a k n : Nat) :
    weight a n (k+1) + weight (a+2^k) n (k+1) = 3/2 * weight a n k ∧
    survivors a n (k+1) + survivors (a+2^k) n (k+1) ≤
      survivors a n k + 3/2 * weight a n k := by
  unfold weight survivors
  induction n with
  | zero => simp [total] <;> grind
  | succ n ih =>
    simp only [total,show a+2^k+n=a+n+2^k by omega]
    have := pair (a+n) k
    grind

theorem budget (a k : Nat) :
    weight a (2^k) k = (3/2 : Rat)^k ∧
    survivors a (2^k) k ≤ 3*(3/2 : Rat)^k - 2 := by
  induction k with
  | zero => simp [weight,survivors,total,height,live];grind
  | succ k ih =>
    have h := sums a k (2^k)
    rw [Nat.pow_succ,Nat.mul_two,Rat.pow_succ]
    unfold weight survivors at *
    rw [halves,halves a (2^k) (2^k) (fun i => live (height i (k+1)))]
    grind

open Classical in
noncomputable def occupied (a : Nat) : Rat :=
  if ∃ x : Cut, Z x ∧ Starts x a then 1 else 0

theorem occupancy (a k : Nat) :
    total a occupied (2^k) ≤ 3*(3/2 : Rat)^k - 2 := by
  have g (i : Nat) : occupied i ≤ live (height i k) := by
    unfold occupied live
    split
    next h =>
      obtain ⟨x,hx,hg⟩ := h
      rw [if_pos (survives hx.2 hg k)]
      grind
    next => split <;> grind
  have u (n : Nat) : total a occupied n ≤ survivors a n k := by
    unfold survivors
    induction n with
    | zero => simp [total] <;> grind
    | succ n ih =>
      simp only [total]
      have := g (a+n)
      grind
  exact Rat.le_trans (u _) (budget a k).2

#print axioms budget
#print axioms occupancy
end Nine.Mahler
