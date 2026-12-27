# 9. Five-dimensional kissing number

Determine the largest size of a set of unit vectors in ℝ⁵ with squared distances between distinct vectors at least 1. Scaling the vectors by two gives the centers of outer unit balls touching a central unit ball.

**Exact value unresolved here.** [The dimension-five record](https://teorth.github.io/optimizationproblems/constants/29a.html) gives the 40-point lower bound. A [later preprint by Tomar](https://www.mefyi.com/papers/kissing-numbers-five-seven/) reports an upper bound of 43. Its proof is external and has not been replayed here.

For an arithmetic stress test, [Wolfram](../Checks/diagnostics.wl) enumerates the vectors in {−1,0,1}⁵ of squared length 2. It returns 40 and minimum squared separation 2. The test cannot rule out other arrangements.

The all-coordinate search in question 5 also explains why testing a fixed grid here is insufficient. For m vectors xᵢ and one real variable uᵢⱼ per pair, take

    Σᵢ (xᵢ·xᵢ−1)² + Σᵢ<ⱼ (‖xᵢ−xⱼ‖²−1−uᵢⱼ²)².

A zero represents exactly a feasible configuration. The degree is at most four. The finite-grid argument of question 5 applies with D = 5m+m(m−1)/2 and M the coefficient norm or a larger bound. Its size prevents evaluation even at m = 41. No conclusion of optimality follows from the calculation.
