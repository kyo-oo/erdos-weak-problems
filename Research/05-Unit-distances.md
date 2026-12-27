# 5. An exact finite search formula for every n

**Scope.** This gives a finite integer expression for the maximum. The size makes it impractical even at small n. It gives neither a simple extremal formula nor a growth estimate. The argument below is a written proof. The abstract single-scale criterion, its propagation lemma and the finite maximum operation have separate Lean checks in [Grid.lean](../Proofs/Grid.lean). The polynomial and geometric steps have not been checked in Lean.

## Formula

Return 0 for n = 0 or 1. For n ≥ 2 define the following integers using only n.

    C = n(n−1)/2                D = 2n+C
    M = 162C                    r = 7^D
    J = (8M+D)(1+6M)^(6D+8)    H = [r(1+J)]^r
    B = H+2                     S = 2 + H(B+1)^r
    Q = 1 + 8(8SM+D)(B+1)^7

Enumerate all subsets E of the C unordered pairs. Use D signed integer coordinates, two per point and one auxiliary coordinate per pair. Independently enumerate every coordinate in [−BQ,BQ]. Write z for the integer vector and Δᵢⱼ for the squared distance using the two **integer** point coordinates. Write vᵢⱼ for the auxiliary integer of that pair.

Keep |E| if at least one z satisfies

    8S [ Q² Σ_{i<j} (vᵢⱼ Δᵢⱼ − Q³)²
         + Q⁴ Σ_{ij∈E} (Δᵢⱼ − Q²)² ] + Σ_l z_l^8  ≤  (B+1)Q^8.

The answer is the largest retained number, adjoining 0. This uses integer arithmetic only. In particular there is no real-coordinate existence oracle in the expression. [Integer implementation](../Checks/unit_formula.py).

## Why no configurations are lost or added

Fix E. Let x be D real coordinates, comprising planar points and auxiliary variables uᵢⱼ. Put dᵢⱼ equal to the squared Euclidean distance. Consider

    P(x) = Σ_{i<j} (uᵢⱼ dᵢⱼ − 1)² + Σ_{ij∈E} (dᵢⱼ − 1)².

P has a zero precisely when n distinct points can realize every edge of E. Every zero forces dᵢⱼ ≠ 0. Conversely use uᵢⱼ = 1/dᵢⱼ for distinct points. Extra unit pairs are allowed. Maximizing over E then gives exactly the number of unit pairs, since the complete unit-edge set of any configuration is itself one of the subsets.

Write ||p|| for the sum of the absolute values of the integer coefficients in a polynomial p, including any parameter variables. Collecting terms gives ||pq|| ≤ ||p|| ||q||. Each d has norm at most 8. Thus P has degree at most 6 and norm at most 162C = M.

For each positive integer s put

    F_s(x) = 8s P(x) + Σ_l x_l^8,     h_s = min_x F_s(x).

The minimum exists. For completeness, a sequence approaching the infimum eventually lies in the box with |x_l|^8 ≤ F_s(0)+1. Repeatedly bisect each coordinate interval and keep a closed subbox containing infinitely many of the remaining terms. The nested coordinate prefixes specify a point, and choosing increasing term indices at increasing depths gives convergence to that point. Finite sums and products preserve these limits, so the infimum is attained.

Three facts drive the formula.

1. h_s is bounded over all s precisely when P has a zero. A zero supplies a uniform bound by evaluation. Conversely if h_s ≤ K, then minimizers satisfy |x_l|^8 ≤ K and P(x) ≤ K/(8s). The same nested-box argument gives a convergent subsequence with limit a zero.
2. h_{s+1} ≤ (1+1/s) h_s. Evaluate the new polynomial at a minimizer for s. This uses only nonnegativity of the eighth powers.
3. For every s ≥ S, h_s lies **outside** the entire closed interval [B,B+1]. We prove this next.

## The determinant bound

At a minimizer the vanishing of the linear coefficient in each single-coordinate increment gives

    x_l^7 = −s ∂P/∂x_l.

Here ∂ means formal polynomial differentiation. Indeed, a nonzero linear coefficient would make the increment negative for sufficiently small displacement of the opposite sign, since the absolute contribution of terms of order at least two is bounded by a constant times the displacement squared for displacements of magnitude at most one.

Take the r monomials whose individual exponents are between 0 and 6. For each monomial b expand F_s b, now using a symbolic s. Whenever an exponent is at least seven, replace one corresponding seventh power by the right side above, choosing the first eligible coordinate. Every replacement reduces total x-degree by at least two, so it terminates. The resulting row of coefficients in the monomial list has integer-polynomial entries in s. Its total coefficient norm is at most J. To see this, the initial norm is at most 8M+D, no initial x-degree exceeds 6D+8, and one simultaneous replacement round multiplies the norm by at most 1+6M. Each formal derivative has norm at most 6M. No reduction uniqueness is required.

Assemble the rows as T(s). Evaluating the monomial column b(x) at a minimizer yields

    T(s)b(x) = h_s b(x).

The column includes 1. Therefore G(s,z) = det(zI−T(s)) vanishes at (s,h_s), since the columns at that value are linearly dependent. This follows directly by expanding the determinant alternately in its columns. G is monic of degree r in z and has integer coefficients. Its norm is at most r! (1+J)^r ≤ H by the permutation expansion.

Write G(s,z) = Σ_{i=0}^e g_i(z)s^i with g_e nonzero. For B ≤ z ≤ B+1 we have |g_e(z)| ≥ 1. For a constant this is integrality. Otherwise, if its degree is d ≥ 1, its leading term has magnitude at least z^d and the remaining terms sum in magnitude to at most H z^(d−1). Since B = H+2 this suffices.

When e ≥ 1 the lower s terms together have magnitude at most H(B+1)^r s^(e−1), strictly less than s^e for s ≥ S. When e = 0 the leading coefficient alone suffices. Thus G cannot vanish there. This proves fact 3.

## Why one finite scale and one grid suffice

If P has a zero, the nondecreasing h_s is bounded and converges to its supremum L. Divide G(s,h_s) = 0 by s^e and take the limit. All lower powers vanish and g_e(L) = 0. The same leading-term argument works for every real z ≥ B, so L < B. In particular h_S < B.

Conversely if h_S ≤ B+1 then h_S < B by fact 3. Since S > B, fact 2 gives h_{S+1} < B+1. Fact 3 puts it below B again. Induction makes the entire tail bounded. Fact 1 supplies a zero.

Finally, when h_S < B every coordinate of a minimizer lies in [−B,B]. Round each down to a multiple of 1/Q. No coordinate leaves the box. A degree-j monomial changes by at most j(B+1)^(j−1)/Q for j ≥ 1, by replacing its factors one at a time. Therefore F_S changes by at most 8(8SM+D)(B+1)^7/Q < 1. The rounded point has score below B+1. Conversely any passing grid point gives h_S ≤ B+1 and therefore an actual zero of P. Multiplication by Q^8 gives exactly the integer inequality above.

## Calculation check

For a small two-variable stress test, [Wolfram code](../Checks/determinant.wl) takes the two squared unit constraints to (0,0) and (1,0) and builds the full 49-by-49 matrix. The characteristic polynomial has degree 83 in s, degree 49 in z and 1,161 nonzero terms. Its highest s coefficient is a nonzero multiple of (128z−41)². The exact zero of the two constraints at (1/2,√3/2) has eighth-power sum 41/128, consistent with the limiting argument. This is a check of the calculation, separate from the general proof.
