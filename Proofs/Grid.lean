import Proofs.Mahler

/- Order-theoretic part of the finite grid test. The link from polynomials
   to these numerical hypotheses is in Research/05-Unit-distances.md. -/
namespace Nine.Grid
set_option maxHeartbeats 900000

/- An increasing sequence avoiding [B,B+1] cannot cross it
    if each step grows by a factor of at most 1+1/s for s>B.
    Values are encoded by the cuts used in the Mahler proof. -/
open Nine.Mahler

theorem gap_propagation {v : Nat → Cut} {S : Nat} {B : Rat}
    (hs : B < (S : Rat))
    (avoid : ∀ s, S≤s → (v s).lt B ∨ (v s).mem (B+1))
    (growth : ∀ s, S≤s → ∀ q : Rat, ¬ (v s).mem q →
      ¬ (v (s+1)).mem (q + q/(s:Rat)))
    (positive : 0 < S) (base : (v S).lt B) :
    ∀ n, S≤n → (v n).lt B := by
  intro n h
  induction n with
  | zero => omega
  | succ s ih =>
    by_cases e : S≤s
    · obtain ⟨q,hq,hq'⟩ := ih e
      rcases avoid (s+1) (by omega) with h|h
      · exact h
      have ht := Rat.natCast_le_natCast.mpr e
      have p := Rat.natCast_pos.mpr (show 0<s by omega)
      have h1 : q/(s:Rat) < 1 := (Rat.div_lt_iff p).mpr (by grind)
      exact (growth s e q hq' ((v (s+1)).lower (by grind) h)).elim
    rw [show s+1=S by omega]
    exact base

/-- Abstract form of the single-scale criterion. The three implications
    represent bounded minimizers, the determinant bound and rounding. -/
theorem grid_exact {v : Nat → Cut} {S : Nat} {B : Rat}
    (realizable passes : Prop)
    (hs : B < (S : Rat)) (positive : 0 < S)
    (avoid : ∀ s, S≤s → (v s).lt B ∨ (v s).mem (B+1))
    (growth : ∀ s, S≤s → ∀ q : Rat, ¬ (v s).mem q →
      ¬ (v (s+1)).mem (q + q/(s:Rat)))
    (limit : (∀ n, S≤n → (v n).lt B) → realizable)
    (small : realizable → (v S).lt B)
    (rounding : (v S).lt B → passes)
    (evaluation : passes → ¬ (v S).mem (B+1)) :
    realizable ↔ passes := by
  constructor
  · exact fun h => rounding (small h)
  intro h
  apply limit
  apply gap_propagation hs avoid growth positive
  rcases avoid S (Nat.le_refl S) with low | high
  · exact low
  exact False.elim (evaluation h high)

/-- A finite list of attainable edge counts always yields its maximum.
    The empty graph contributes zero. -/
def best : List Nat → Nat
  | [] => 0
  | x::xs => max x (best xs)

theorem best_spec (xs : List Nat) :
    (best xs = 0 ∨ best xs ∈ xs) ∧ (∀ k ∈ xs, k ≤ best xs) := by
  induction xs with
  | nil => simp [best]
  | cons x xs ih =>
    simp only [best, List.mem_cons]
    constructor
    · by_cases h : best xs ≤ x
      · exact .inr (.inl (Nat.max_eq_left h))
      rw [Nat.max_eq_right (show x≤best xs by omega)]
      exact ih.1.imp_right Or.inr
    · intro k hk
      rcases hk with rfl|h
      · exact Nat.le_max_left _ _
      exact Nat.le_trans (ih.2 k h) (Nat.le_max_right _ _)

#print axioms grid_exact
#print axioms best_spec
#print axioms gap_propagation
end Nine.Grid
