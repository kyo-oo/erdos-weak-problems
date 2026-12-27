# 2. Distinct distances in dimension at least four

**Yes, by an external result.** No independent derivation from the three source repositories is certified here.

For every fixed integer d ≥ 4 and N ≥ 2, let Δ(P) be the set of positive Euclidean distances determined by an N-point subset P of ℝᵈ. The question asks for at least N^(2/d−o(1)) distances, uniformly over P.

The [OpenAI preprint](https://github.com/openai/math/tree/main/preprints/The-higher-dimensional-Erdos-distinct-distances-conjecture-September-23-2026) gives a lower bound c_d N^(2/d) for every d ≥ 3 with c_d positive and independent of P and N. For every ε > 0 the factor c_d exceeds N^(−ε) for sufficiently large N. This gives exactly the requested asymptotic implication. [Yao Xu’s Lean theorem and replay record](https://erdosproblems.ai/wiki/library/distance_problems/xu_2026_higher_dimensional_erdos_distinct_distances_bound_lean_4/jsp_000900) cover both the lower and matching upper bound. That external proof was neither imported nor replayed in this branch.

A count of point pairs cannot alone give the desired exponent by assuming a bound on the largest distance class. In four coordinates take equal numbers of points on the unit circles in the first and last coordinate pairs. Every cross pair has squared distance 2. For even N that is N²/4 equal distances. Appending zeros works in all higher dimensions. Thus the most frequent distance alone gives no growing lower bound by division of the total pair count.
