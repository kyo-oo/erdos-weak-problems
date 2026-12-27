# 3. Chromatic number of the plane

Find the least positive k admitting a map ℝ² → {1,…,k} such that every unit pair receives different colors. No measurability, lattice or periodicity assumption is allowed.

**Exact value unresolved here.** The [optimization problem record](https://teorth.github.io/optimizationproblems/constants/27a.html) reports a replayed Lean lower bound of 6 and an upper bound of 7.

## Why a proposed six-color coding fails

Using a two-coordinate residue rule on triangular centers, consider c(i,j) = ai+bj mod 6. A sufficient separation condition for the proposed cells was that every nonzero displacement with i²+ij+j² ≤ 6 change color. [Wolfram](../Checks/diagnostics.wl) found no qualifying pair of coefficients modulo 6. This rules out this sufficient-condition route. It gives no lower bound on arbitrary colorings.
