# 7. Multiplicity in Pascal’s triangle

Is there an absolute integer C such that for every integer t > 1 the number of pairs (n,k) with 0 ≤ k ≤ n and binom(n,k) = t is at most C? Both symmetric positions count.

**Unresolved here.** [The interior multiplicity paper](https://arxiv.org/abs/2106.03335) makes the distinction between interior entries and a uniform bound on the full triangle.

Strict growth with n at a fixed positive column controls one occurrence per column. It cannot simply be added over a fixed list of columns since k is unbounded. For example 3003 appears at columns 1, 2, 5 and 6 on the left and also at their four reflections. The [Wolfram check](../Checks/diagnostics.wl) recovers eight positions in its stated range. This precludes C below 8. It gives no uniform upper bound.
