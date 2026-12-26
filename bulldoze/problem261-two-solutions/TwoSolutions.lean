/-
# ERDŐS #261 — WEAKENED SUB-QUESTION [Er88c]: KILLED AFFIRMATIVELY

The main questions of Erdős #261 ask whether every n admits

    n / 2^n  =  Σ_k a_k / 2^{a_k}      (distinct integers a_k ≥ 1),

and whether some rational x has 2^{ℵ₀} solutions of

    x  =  Σ_k a_k / 2^{a_k}.

In [Er88c] Erdős WEAKENS the second question to: does there exist a
rational x with at least TWO distinct solutions?

## THE KILL

    x = 1/2 has (at least) THREE representations:

      {2}       :   2/4                      = 1/2
      {3,6,8}   :   3/8   + 6/64  + 8/256    = 1/2
      {4,5,6}   :   4/16  + 5/32  + 6/64     = 1/2

each checkable by hand in one line (all sum to 128/256).

This answers the weakened question of [Er88c] in the AFFIRMATIVE.
Found by the pattern-collision census (this directory,
collision_census2.py): the corrected algebraic characterization of
Kill #2 — a pattern P ⊆ {1..J} (max offset J) certifies n iff

    n · (2^J − A_P) = S_P,   A_P = Σ_{j∈P} 2^{J−j},  S_P = Σ_{j∈P} j·2^{J−j}

— is a function P ↦ n, but NOT injective in the reverse direction once
solutions are collected per VALUE x = n/2^n: n = 1 and n = 2 both give
x = 1/2, and each carries its own pattern families. Deduplicated by
piece-set, x = 1/2 owns (to J = 16) the distinct solutions

    {2},  {3,6,8},  {4,5,6},  {4,5,7,8,11,13,14},  ...

The Borwein–Loring family supplies {2} (n=1, m=1) only; the remaining
collisions are new structure sitting inside the walk-certified pattern
space that TUZ20's per-n enumeration framed but never assembled per-x.

## FORMAL ENCODING (core Lean 4 only; no Mathlib; no sorry; no new axioms)

A finite set S of pieces with all pieces in the window [1, L] is scaled
to integers by multiplying by 2^L (legal: a ≤ L for every piece):

    sumScaled L S  =  Σ_{a ∈ S} a · 2^{L−a}.

Then, exactly,

    Σ_{a ∈ S} a / 2^a  =  (sumScaled L S) / 2^L,

so  x = 1/2  is represented by S at window L = 8  iff

    sumScaled 8 S = 2^7 = 128

with S nodup and all pieces in [1, 8]. All proofs below are closed by
`decide` on numbers ≤ 256 — no OOM surface.

## §-MAP

* §1  pow2, sumScaled (monomorphic Nat engine)
* §2  the three representations of 1/2 (decide)
* §3  THE WEAKENED QUESTION: two distinct solutions (main theorem)
* §4  THREE pairwise-distinct solutions (strengthening)
* §5  the sub-block collision {4,5} ≅ {3,8} (13/32 = 13/32), the
       mechanism that grafts further collisions onto any representation
       containing the block {4,5} in the window
* §6  receipts (Rat sums via #eval — compiler-evaluated, exact) and
       axiom gates.
-/

-- ===========================================================================
-- §1  THE SCALED-INTEGER ENGINE (pure Nat, kernel-computable)
-- ===========================================================================

def pow2 : Nat → Nat
  | 0 => 1
  | k + 1 => 2 * pow2 k

/-- Σ_{a ∈ S} a · 2^{L−a}  — x = 1/2 represented at window L iff = 2^{L−1}. -/
def sumScaled (L : Nat) (S : List Nat) : Nat :=
  (S.map (fun a => a * pow2 (L - a))).sum

/-- The rational value Σ_{a ∈ S} a / 2^a (receipts only; proofs stay in Nat). -/
def sumR (S : List Nat) : Rat :=
  (S.map (fun a : Nat => (Nat.cast a : Rat) / (Nat.cast (pow2 a) : Rat))).sum

-- ===========================================================================
-- §2  THE THREE REPRESENTATIONS OF 1/2 (each one line by hand)
-- ===========================================================================

-- 2/4 = 1/2:
theorem rep_one_piece : sumScaled 8 [2] = 2 ^ 7 := by decide

-- 3/8 + 6/64 + 8/256 = 96/256 + 24/256 + 8/256 = 128/256 = 1/2:
theorem rep_three_spread : sumScaled 8 [3, 6, 8] = 2 ^ 7 := by decide

-- 4/16 + 5/32 + 6/64 = 64/256 + 40/256 + 24/256 = 128/256 = 1/2:
theorem rep_three_consecutive : sumScaled 8 [4, 5, 6] = 2 ^ 7 := by decide

-- ===========================================================================
-- §3  THE WEAKENED QUESTION OF [Er88c] — MAIN THEOREM
-- ===========================================================================

/-- **Erdős #261, weakened sub-question [Er88c] — AFFIRMATIVE.**
There exists a rational (namely x = 1/2, i.e. scaled sum 2^7 at window
L = 8) with TWO distinct representations x = Σ a_k / 2^{a_k}: the
witness lists are nodup, all pieces are distinct positive integers in
[1, 8], and both carry the identical scaled sum 2^7 = 128 = 2^8 · (1/2). -/
theorem erdos261_weakened_two_solutions :
    ∃ (S₁ S₂ : List Nat),
      S₁ ≠ S₂ ∧
      S₁.Nodup ∧ S₂.Nodup ∧
      (∀ a ∈ S₁, 0 < a ∧ a ≤ 8) ∧ (∀ a ∈ S₂, 0 < a ∧ a ≤ 8) ∧
      sumScaled 8 S₁ = 2 ^ 7 ∧ sumScaled 8 S₂ = 2 ^ 7 := by
  refine ⟨[2], [3, 6, 8], by decide, by decide, by decide, by decide,
    by decide, by decide⟩

-- ===========================================================================
-- §4  STRENGTHENING — THREE PAIRWISE-DISTINCT REPRESENTATIONS
-- ===========================================================================

/-- x = 1/2 has THREE pairwise-distinct representations. -/
theorem erdos261_three_solutions :
    ∃ (S₁ S₂ S₃ : List Nat),
      S₁ ≠ S₂ ∧ S₁ ≠ S₃ ∧ S₂ ≠ S₃ ∧
      S₁.Nodup ∧ S₂.Nodup ∧ S₃.Nodup ∧
      (∀ a ∈ S₁, 0 < a ∧ a ≤ 8) ∧ (∀ a ∈ S₂, 0 < a ∧ a ≤ 8) ∧
      (∀ a ∈ S₃, 0 < a ∧ a ≤ 8) ∧
      sumScaled 8 S₁ = 2 ^ 7 ∧ sumScaled 8 S₂ = 2 ^ 7 ∧
      sumScaled 8 S₃ = 2 ^ 7 := by
  refine ⟨[2], [3, 6, 8], [4, 5, 6], by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide⟩

-- ===========================================================================
-- §5  THE SUB-BLOCK COLLISION {4,5} ≅ {3,8}  (13/32 = 13/32)
-- ===========================================================================

/-- The two-piece block {4,5} and the two-piece block {3,8} carry the
identical value 4/16 + 5/32 = 13/32 = 3/8 + 8/256. Any representation
containing the block {4,5} inside the window therefore admits a sibling
with {3,8} grafted in — the collision-generation mechanism. -/
theorem block_swap :
    sumScaled 8 [4, 5] = sumScaled 8 [3, 8] := by decide

theorem block_swap_value : sumScaled 8 [4, 5] = 104 := by decide

-- ===========================================================================
-- §6  RECEIPTS (compiler-evaluated, exact) + AXIOM GATES
-- ===========================================================================

-- The three rational sums, exact values (each prints 1/2):
#eval sumR [2]
#eval sumR [3, 6, 8]
#eval sumR [4, 5, 6]

-- The scaled receipts (each prints 128):
#eval (sumScaled 8 [2], sumScaled 8 [3, 6, 8], sumScaled 8 [4, 5, 6])

-- All three rational sums coincide:
#eval (sumR [2] == sumR [3, 6, 8] && sumR [3, 6, 8] == sumR [4, 5, 6])

-- The sub-block collision receipt (both 104):
#eval (sumScaled 8 [4, 5], sumScaled 8 [3, 8])

#print axioms erdos261_weakened_two_solutions
#print axioms erdos261_three_solutions
#print axioms block_swap

/-! ## Further results -/

/-- Separate the binary mask from its first moment. -/
def maskMass (J : Nat) (P : List Nat) := (P.map (fun j => pow2 (J-j))).sum

theorem shifted_pattern_sum (J n : Nat) (P : List Nat) :
    sumScaled (n+J) (P.map (fun j => n+j)) =
      n * maskMass J P + sumScaled J P := by
  induction P with
  | nil => simp [sumScaled, maskMass]
  | cons j P ih =>
    simp only [sumScaled, maskMass, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, Nat.add_sub_add_left, Nat.add_mul, Nat.mul_add]
    omega

/-- An exact collision at a positive origin characterizes its mask.
The positive moment rules out the empty and zero-only masks. -/
theorem pattern_collision_iff (J n : Nat) (P : List Nat) (hp : 0 < sumScaled J P) :
    sumScaled (n+J) (P.map (fun j => n+j)) = n * pow2 J ↔
      maskMass J P < pow2 J ∧ n * (pow2 J - maskMass J P) = sumScaled J P := by
  rw [shifted_pattern_sum, Nat.mul_sub]
  constructor
  · intro h
    constructor
    · apply Nat.lt_of_not_ge
      intro hle
      have := Nat.mul_le_mul_left n hle
      omega
    · omega
  · intro h
    omega

theorem pattern_unique_origin (J n m : Nat) (P : List Nat) (hp : 0 < sumScaled J P)
    (hn : sumScaled (n+J) (P.map (fun j => n+j)) = n * pow2 J)
    (hm : sumScaled (m+J) (P.map (fun j => m+j)) = m * pow2 J) : n = m := by
  obtain ⟨hlt, he⟩ := (pattern_collision_iff J n P hp).mp hn
  exact Nat.eq_of_mul_eq_mul_right (Nat.sub_pos_of_lt hlt)
    (he.trans ((pattern_collision_iff J m P hp).mp hm).2.symm)

#print axioms pattern_unique_origin

/-! ## Two binary cuts for short returns

A t-bit mask has integer value N. Its contribution after position k,
scaled at k+t, is k*N plus its first moment. Bit zero has offset t.
The results here certify the finite identities and estimates. The
asymptotic counting argument is separate.
-/
namespace ShortReturns

set_option maxHeartbeats 1500000

/-- First moment of the bottom w bits, with offset t at bit zero. -/
def part (t : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | w+1, n => t*(n%2) + 2*part (t-1) w (n/2)

/-- Exact contribution of t successive binary choices. -/
def cost (k : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | t+1, n => (k+t+1)*(n%2) + 2*cost k t (n/2)

theorem cost_eq (k t n : Nat) (hn : n < 2^t) :
    cost k t n = k*n + part t t n := by
  induction t generalizing n with
  | zero =>
    have e : n = 0 := by simp at hn; omega
    simp [e,cost,part]
  | succ t ih =>
    rw [Nat.pow_succ] at hn
    rw [cost,part,Nat.add_sub_cancel,ih (n/2) (by omega)]
    have := Nat.mod_add_div n 2
    grind

theorem part_lt (t w n : Nat) : part t w n ≤ t*(2^w - 1) := by
  induction w generalizing t n with
  | zero => simp [part]
  | succ w ih =>
    have e := Nat.mul_le_mul_right (2^w-1) (show t-1 ≤ t by omega)
    have h := Nat.le_trans (ih (t-1) (n/2)) e
    have a : t*(n%2) ≤ t := by
      have := Nat.mul_le_mul_left t (show n%2 ≤ 1 by omega)
      simpa using this
    have hp : 0 < (2:Nat)^w := Nat.pow_pos (by decide)
    rw [part,Nat.pow_succ, show 2^w * 2 - 1 = (2^w-1)*2+1 by omega,
      Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc]
    omega

theorem part_split (t w b n : Nat) :
    part t (w+b) n = part t w n + 2^w * part (t-w) b (n/2^w) := by
  induction w generalizing n t with
  | zero => simp [part]
  | succ w ih =>
    rw [Nat.succ_add, part, part, ih, Nat.pow_succ,
      Nat.mul_comm (2^w) 2, ← Nat.div_div_eq_div_mul,
      show t-(w+1) = t-1-w by omega]
    grind

theorem part_mod (t w n : Nat) : part t w (n%2^w) = part t w n := by
  induction w generalizing n t with
  | zero => rfl
  | succ w ih =>
    rw [Nat.pow_succ, Nat.mul_comm (2^w) 2, Nat.mod_mul, part, part,
      Nat.add_mul_mod_self_left, Nat.mod_mod, Nat.add_mul_div_left _ _ (by decide : 0 < 2),
      Nat.div_eq_of_lt (Nat.mod_lt _ (by decide : 0 < 2)), Nat.zero_add, ih]

private theorem block_cancel (t b u x y : Nat) (e : x/2^b = y/2^b) :
    (part t (b+u) x : Int) - part t (b+u) y =
      (part t b x : Int) - part t b y := by
  rw [part_split, part_split t b u y, e]
  omega

private theorem band_cancel (t w v x y : Nat) (e : x/2^w%2^v = y/2^w%2^v) :
    (part t (w+v) x : Int) - part t (w+v) y =
      (part t w x : Int) - part t w y := by
  have h : part (t-w) v (x/2^w) = part (t-w) v (y/2^w) := by
    rw [← part_mod (t-w) v (x/2^w), e, part_mod]
  rw [part_split, part_split t w v y, h]
  omega

/-- Along the two rows the high bits coincide. Along the two columns
the intermediate bits coincide. Only the low w bits affect the result. -/
theorem two_cut_bound (t w v u a b c d : Nat)
    (ha : a/2^(w+v) = b/2^(w+v)) (hc : c/2^(w+v) = d/2^(w+v))
    (hac : a/2^w%2^v = c/2^w%2^v) (hbd : b/2^w%2^v = d/2^w%2^v) :
    let I := fun n => (part t (w+v+u) n : Int)
    (I a - I b - (I c - I d)).natAbs ≤ 2 * (t*(2^w-1)) := by
  dsimp only
  rw [block_cancel t _ u a b ha, block_cancel t _ u c d hc]
  have ac := band_cancel t w v a c hac
  have bd := band_cancel t w v b d hbd
  have aa := part_lt t w a
  have bb := part_lt t w b
  have cc := part_lt t w c
  have dd := part_lt t w d
  omega

#print axioms cost_eq
#print axioms two_cut_bound
end ShortReturns

namespace ShortReturns

set_option maxHeartbeats 2000000

/-- Deviation of a mask difference from its rational prediction,
with denominators cleared. -/
def errorTerm (k C s x y : Int) := k*k*(x-y)-s*C

theorem error_identity (k C r s x y u v : Int)
    (hx : (k+r)*x+u = C) (hy : (k+r+s)*y+v = C) :
    errorTerm k C s x y = -s*((r+s)*y+v) - k*r*(x-y) - k*(u-v) := by
  unfold errorTerm
  grind

/-- Four masks with a common scaled cost yield an integer test for
2*h*j*C/k^3. Only the mixed first moment appears with weight k^2. -/
theorem rectangle_identity (k C h j a b c d u v w z : Int)
    (ha : k*a+u=C) (hb : (k+h)*b+v=C)
    (hc : (k+j)*c+w=C) (hd : (k+h+j)*d+z=C) :
    k*k*k*(a-b-(c-d))-2*h*j*C =
      h*errorTerm k C j b d + j*errorTerm k C h c d -
      k*k*(u-v-(w-z)) := by
  unfold errorTerm
  grind

theorem rectangle_bound (k C h j a b c d u v w z : Int)
    (ha : k*a+u=C) (hb : (k+h)*b+v=C)
    (hc : (k+j)*c+w=C) (hd : (k+h+j)*d+z=C) :
    (k*k*k*(a-b-(c-d))-2*h*j*C).natAbs ≤
      h.natAbs * (errorTerm k C j b d).natAbs +
      j.natAbs * (errorTerm k C h c d).natAbs +
      k.natAbs*k.natAbs*(u-v-(w-z)).natAbs := by
  rw [rectangle_identity k C h j a b c d u v w z ha hb hc hd]
  refine Nat.le_trans (Int.natAbs_sub_le _ _) ?_
  apply Nat.add_le_add
  · simpa only [Int.natAbs_mul] using
      Int.natAbs_add_le (h*errorTerm k C j b d) (j*errorTerm k C h c d)
  · simp only [Int.natAbs_mul, Nat.le_refl]

/-- Clearing denominators in the chord identity for the two predicted
coordinates. No analytic approximation is needed for the ratio. -/
theorem chord (x y : Int) :
    (y^3-x^3)*(x+y) = (y^2-x^2)*(x^2+x*y+y^2) := by grind

/-- Exact numerator when the first endpoint moves from a to x.
On a positive interval the right-hand factors give the strict separation
of the ratios after division by a*x*(a+y)*(x+y). -/
theorem chord_separation (x a y : Int) :
    (x^2+x*y+y^2)*a*(a+y) - (a^2+a*y+y^2)*x*(x+y) =
      (a-x)*y*((a+y)*(x+y)-a*x) := by grind

#print axioms error_identity
#print axioms rectangle_bound
#print axioms chord_separation
end ShortReturns

namespace ShortReturns

set_option maxHeartbeats 4000000

/-- Use exact denominators for long gaps. The high-order error of a
linear prediction is absent from this integer identity. -/
theorem exact_pair (k C j a c u w : Int)
    (ha : k*a+u=C) (hc : (k+j)*c+w=C) :
    j*C - k*(k+j)*(a-c) = (k+j)*(u-w) + j*w := by grind

def denom (k h j : Int) := k*(k+h)*(k+j)*(k+h+j)

theorem exact_rectangle (k C h j a b c d u v w z : Int)
    (ha : k*a+u=C) (hb : (k+h)*b+v=C)
    (hc : (k+j)*c+w=C) (hd : (k+h+j)*d+z=C) :
    h*j*(2*k+h+j)*C - denom k h j*(a-b-(c-d)) =
      (k+h)*(k+j)*(k+h+j)*(u-v-(w-z)) +
      j*(k+h)*(k+h+j)*(w-z) +
      h*(k+j)*(k+h+j)*(v-z) +
      h*j*(2*k+h+j)*z := by
  unfold denom
  grind

/-- Explicit error budget for the exact mixed prediction. The four
bounds correspond to the cuts W, B, M and the whole word. -/
theorem exact_rectangle_bound (k C h j a b c d u v w z : Int)
    (ha : k*a+u=C) (hb : (k+h)*b+v=C)
    (hc : (k+j)*c+w=C) (hd : (k+h+j)*d+z=C)
    (W B M H : Nat) (hw : (u-v-(w-z)).natAbs ≤ W)
    (hb' : (w-z).natAbs ≤ B) (hm : (v-z).natAbs ≤ M) (hh : z.natAbs ≤ H) :
    (h*j*(2*k+h+j)*C - denom k h j*(a-b-(c-d))).natAbs ≤
      ((k+h)*(k+j)*(k+h+j)).natAbs*W +
      (j*(k+h)*(k+h+j)).natAbs*B +
      (h*(k+j)*(k+h+j)).natAbs*M +
      (h*j*(2*k+h+j)).natAbs*H := by
  rw [exact_rectangle k C h j a b c d u v w z ha hb hc hd]
  have mul (s t : Int) (N : Nat) (e : t.natAbs ≤ N) :
      (s*t).natAbs ≤ s.natAbs*N := by
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul_left _ e
  refine Nat.le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add ?_ (mul _ _ _ hh))
  refine Nat.le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add ?_ (mul _ _ _ hm))
  exact Nat.le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add (mul _ _ _ hw) (mul _ _ _ hb'))

/-- Cleared difference of 1/(x(x+j)) and 1/(y(y+j)).
Apply also at (x+h,y+h) to obtain the exact chord ratio. -/
theorem chord_factor (x y j : Int) :
    y*(y+j) - x*(x+j) = (y-x)*(x+y+j) := by grind

/-- Reusing the same two bands forces a simultaneous near-integer test.
The first coordinate uses the multiple B*(a/B-c/B), the second uses
the integer a-b-c+d. All estimates are for cleared numerators. -/
theorem near_lattice (k C h j a b c d u v w z B m : Int)
    (ha : k*a+u=C) (hb : (k+h)*b+v=C)
    (hc : (k+j)*c+w=C) (hd : (k+h+j)*d+z=C)
    (L A R S T V : Nat) (hl : (a-c-B*m).natAbs ≤ L)
    (hu : (u-w).natAbs ≤ A) (hw : (u-v-(w-z)).natAbs ≤ R)
    (hb' : (w-z).natAbs ≤ S) (hm : (v-z).natAbs ≤ T)
    (hz : z.natAbs ≤ V) (hw' : w.natAbs ≤ V) :
    (j*C-k*(k+j)*B*m).natAbs ≤ (k+j).natAbs*A + j.natAbs*V + (k*(k+j)).natAbs*L ∧
    (h*j*(2*k+h+j)*C - denom k h j*(a-b-(c-d))).natAbs ≤
      ((k+h)*(k+j)*(k+h+j)).natAbs*R +
      (j*(k+h)*(k+h+j)).natAbs*S +
      (h*(k+j)*(k+h+j)).natAbs*T +
      (h*j*(2*k+h+j)).natAbs*V := by
  refine ⟨?_,exact_rectangle_bound k C h j a b c d u v w z ha hb hc hd R S T V hw hb' hm hz⟩
  have eq := exact_pair k C j a c u w ha hc
  have e : j*C-k*(k+j)*B*m =
      (k+j)*(u-w) + j*w + k*(k+j)*(a-c-B*m) := by grind
  rw [e]
  have mul (s t : Int) (N : Nat) (ht : t.natAbs ≤ N) :
      (s*t).natAbs ≤ s.natAbs*N := by rw [Int.natAbs_mul]; exact Nat.mul_le_mul_left _ ht
  refine Nat.le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add ?_ (mul _ _ _ hl))
  exact Nat.le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add (mul _ _ _ hu) (mul _ _ _ hw'))

#print axioms exact_rectangle
#print axioms near_lattice
end ShortReturns

namespace ShortReturns

set_option maxHeartbeats 2000000

private theorem slots (n b : Nat) (f : Nat → Nat)
    (hb : ∀ i, i < n → f i < b)
    (hi : ∀ i j, i < j → j < n → f i ≠ f j) : n ≤ b := by
  induction n generalizing b f with
  | zero => omega
  | succ n ih =>
    have last := hb n (by omega)
    let g := fun i => if f i = b-1 then f n else f i
    have bd : ∀ i, i < n → g i < b-1 := by
      intro i h
      have := hb i (by omega)
      have hn := hi i n h (by omega)
      unfold g
      split <;> omega
    have inj : ∀ i j, i < j → j < n → g i ≠ g j := by
      intro i j h e
      have a := hi i j h (by omega)
      have c := hi i n (by omega) (by omega)
      have d := hi j n e (by omega)
      unfold g
      split <;> split <;> omega
    have := ih (b-1) g bd inj
    omega

private theorem next_slot (a b r D : Nat) (h : a < b) (e : r < D) :
    a*D+r < b*D := by
  have := Nat.mul_le_mul_right D h
  rw [Nat.succ_mul] at this
  omega

private theorem read_slot (a b r s D : Nat) (u : r < D) (v : s < D)
    (e : a*D+r=b*D+s) : a=b ∧ r=s := by
  have ha := fun h : a < b => next_slot _ _ _ _ h u
  have hb := fun h : b < a => next_slot _ _ _ _ h v
  have eq : a=b := by
    by_cases l : a < b
    · have := ha l; omega
    by_cases m : b < a
    · have := hb m; omega
    omega
  subst b
  omega

private def minor (r E v x : Nat) : Nat :=
  v*(E/r+1) + x%(E/r+1)

private theorem minor_lt (r E v x : Nat) (hv : v < r) :
    minor r E v x < r+E := by
  have h := next_slot v r _ _ hv (Nat.mod_lt x (Nat.succ_pos _ : 0 < E/r+1))
  rw [Nat.mul_succ r] at h
  exact Nat.lt_of_lt_of_le h (by have := Nat.mul_div_le E r; omega)

private theorem minor_inj (r E v w x y : Nat) (hr : 0 < r)
    (xy : x < y) (sep : v=w → (y-x)*r ≤ E) :
    minor r E v x ≠ minor r E w y := by
  intro eq
  have hd : 0 < E/r+1 := Nat.succ_pos _
  obtain ⟨ve,me⟩ := read_slot v w _ _ _ (Nat.mod_lt x hd) (Nat.mod_lt y hd) eq
  have dif := (Nat.le_div_iff_mul_le hr).mpr (sep ve)
  let d := E/r+1
  have ax := Nat.mod_add_div x d
  have ay := Nat.mod_add_div y d
  change x%d=y%d at me
  have h : x/d < y/d := by
    apply Classical.byContradiction
    intro e
    have := Nat.mul_le_mul_left d (show y/d ≤ x/d by omega)
    omega
  have h' := Nat.mul_le_mul_left d h
  rw [Nat.mul_succ] at h'
  have less : y-x < d := Nat.lt_succ_of_le dif
  change 0 < d at hd
  omega

/-- Finite form of the occupied-index estimate. There are n successive
gaps, with starts m in [0,P]. For each gap length l ≤ A allow l*R
possible integer witnesses. Starts sharing that length and witness
are within E/(l*R). The last occupied index is counted separately. -/
theorem occupied_bound (n A R E P : Nat) (m gap val : Nat → Nat)
    (ha : 0 < A) (hr : 0 < R)
    (pos : ∀ i, i < n → 0 < gap i)
    (span : ∀ i, i < n → m i ≤ P)
    (ord : ∀ i j, i < j → j < n → m i + gap i ≤ m j)
    (cap : ∀ i, i < n → gap i ≤ A → val i < gap i * R)
    (sep : ∀ i j, i < j → j < n → gap i ≤ A → gap i = gap j →
      val i = val j → (m j - m i)*(gap i*R) ≤ E) :
    n+1 ≤ A*(A*R+E) + P/A + 2 := by
  let D := A*R+E
  let u := fun i => minor (gap i*R) E (val i) (m i)
  let f := fun i => if gap i ≤ A then (gap i-1)*D+u i else A*D+m i/A
  have hu : ∀ i, i < n → gap i ≤ A → u i < D := by
    intro i h e
    have a := minor_lt _ E _ (m i) (cap i h e)
    have := Nat.mul_le_mul_right R e
    unfold u D
    omega
  have sm : ∀ i, i < n → gap i ≤ A → f i < A*D := by
    intro i h e
    have := pos i h
    simp only [f, if_pos e]
    exact next_slot (gap i-1) A (u i) D (by omega) (hu i h e)
  have bd : ∀ i, i < n → f i < A*D+P/A+1 := by
    intro i h
    by_cases e : gap i ≤ A
    · exact Nat.lt_of_lt_of_le (sm i h e) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_succ _))
    · have := Nat.div_le_div_right (c := A) (span i h)
      simp only [f, if_neg e]
      omega
  have inj : ∀ i j, i < j → j < n → f i ≠ f j := by
    intro i j h hj eq
    have hi : i < n := by omega
    have a := pos i hi
    have b := pos j hj
    have c := ord i j h hj
    by_cases p : gap i ≤ A
    · by_cases q : gap j ≤ A
      · simp only [f, if_pos p, if_pos q] at eq
        obtain ⟨ge,ue⟩ := read_slot _ _ _ _ _ (hu i hi p) (hu j hj q) eq
        have g : gap i = gap j := by omega
        unfold u at ue
        rw [← g] at ue
        exact minor_inj _ _ _ _ _ _ (Nat.mul_pos a hr) (by omega) (sep i j h hj p g) ue
      · have := sm i hi p
        simp only [f, if_neg q, if_pos p] at eq
        simp only [f, if_pos p] at this
        rw [eq] at this
        exact Nat.not_lt_of_ge (Nat.le_add_right _ _) this
    · by_cases q : gap j ≤ A
      · have := sm j hj q
        simp only [f, if_neg p, if_pos q] at eq
        simp only [f, if_pos q] at this
        rw [← eq] at this
        exact Nat.not_lt_of_ge (Nat.le_add_right _ _) this
      · simp only [f, if_neg p, if_neg q] at eq
        have t := Nat.lt_mul_div_succ (m j) ha
        rw [Nat.mul_add,Nat.mul_one] at t
        have r := Nat.mul_div_le (m i) A
        rw [show m j/A = m i/A by omega] at t
        omega
  have := slots _ _ f bd inj
  unfold D at this
  omega

#print axioms occupied_bound
end ShortReturns

namespace ShortReturns
/-- Within a translated t-bit window, the deviation from the linear
prediction is bounded by t times the selected mask, including zeros. -/
theorem relative_moment (t n : Nat) : part t t n ≤ t*n := by
  induction t generalizing n with
  | zero => simp [part]
  | succ t ih =>
    rw [part,Nat.add_sub_cancel]
    have := Nat.mul_le_mul_left 2 (ih (n/2))
    have hn := Nat.mod_add_div n 2
    have aux : (t+1)*n = (t+1)*(n%2) + 2*(t*(n/2)) + 2*(n/2) := by grind
    omega

/-- Two distinct masks giving the same cost at a common origin
must be separated in relative size by this factor. -/
theorem collision_ratio (k t a b : Nat) (ha : a < 2^t) (hb : b < 2^t)
    (hc : cost k t a = cost k t b) : k*b ≤ (k+t)*a := by
  rw [cost_eq k t a ha,cost_eq k t b hb] at hc
  have := relative_moment t a
  rw [Nat.add_mul]
  omega
#print axioms collision_ratio
end ShortReturns
