# 1. An integer criterion for Mahler's strict half intervals

[Lean proof](../Proofs/Mahler.lean) · Lean 4.33.0-rc2 · imports only Init

Let S be **any unbounded set of natural numbers**. The following statements are equivalent.

1. There is a real ξ > 0 with fractional part of ξ(3/2)^n strictly below 1/2 for every integer n ≥ 0.
2. Some positive integer a has the following property. Set A₀ = a and Aₙ₊₁ = ⌊(3Aₙ+1)/2⌋. For every B there exists a **single** m ∈ S with m ≥ B such that for every 0 ≤ n ≤ B the following strict comparison holds, where k = m−n.

   **2^(k+1) (Aₘ+1) < 3^k (2Aₙ+1).**

This even permits S to consist of powers of two, or any unbounded subsequence of them. There is no restriction on ξ beyond the original definition. The same seed must pass every horizon. No existence or nonexistence conclusion follows just from this equivalence.

## Proof

Write wₙ = (2/3)^n. At level n the half interval for integer part b has endpoints wₙ b and wₙ(b+1/2). Two successive intervals containing ξ force 3b ≤ 2b′ ≤ 3b+1 by their strict overlap and integrality. This determines the recurrence. If the initial integer part is zero all subsequent ones are zero, forcing ξ = 0.

Put Lₙ = wₙ Aₙ, Uₙ = Lₙ+wₙ/2 and Rₙ = Lₙ+wₙ. The recurrence makes L nondecreasing and R nonincreasing. Every Lᵢ lies below every Rⱼ. Their separation at a shared stage shrinks to zero. The file proves (n+1)w₂ₙ ≤ 1 and derives shrinking for every positive rational tolerance.

The unique candidate is the real with lower rational cut {q | q < Lᵢ for some i}. A valid ξ has this cut, since for q < ξ one can separate q and ξ by a rational and then make the window smaller than the separation. The candidate is a genuine nonempty, bounded, downward closed, rounded cut. Strict upper comparison with U means some rational strictly below U lies outside the cut. This matters when the candidate is exactly on a forbidden upper endpoint.

If ξ is valid, for each n choose such a separating rational r < Uₙ. For sufficiently large m in S, Rₘ = Lₘ+wₘ ≤ r+wₘ < Uₙ. Monotonicity of R lets the latest of finitely many such checkpoints handle every n ≤ B at once. Conversely, these inequalities put the candidate at or above Lₙ and strictly below Uₙ at every level. Clearing denominators in Rₘ < Uₙ gives the displayed integer test. This proves both directions.

## Inspect

- `forced` derives the integer evolution.
- `reconstruction` identifies every rational comparison with the candidate cut.
- `all_schedules` works for a prescribed initial interval.
- `clear` clears powers of two and three.
- `audit_iff` synchronizes the strict witnesses.
- `mahler_iff_integer_audits` proves the full equivalence.

The new comparison combines the repositories' coherent observation, carry reconstruction and scaled prefix inequalities. The literature already contains the ceiling recurrence and tail criteria. Priority of this synchronized formulation has not been established.
