# 6. Four over n

For each n ≥ 2, do there exist positive integers x, y, z with 4/n = 1/x + 1/y + 1/z? Repetitions are allowed.

**Reduction to primes one mod twenty four, proved in Lean.** The [new module](../Proofs/Straus.lean) proves, unconditionally and with no outside theorems:

- **Uniform families.** A solution exists whenever n is even, or 3 divides n, or n ≡ 3 (mod 4), or n ≡ 5 (mod 12), or n ≡ 13 (mod 24). The witnesses are explicit polynomials in n; for example n ≡ 5 (mod 12) takes x = (n+3)/4, y = n(n+7)/12, z = xy, and n ≡ 13 (mod 24) takes x = (n+3)/4, w = nx, y = (w+2)/3, z = w(w+2)/6.
- **Divisor scaling.** If m has a solution then every multiple mk has one, by multiplying all denominators by k.
- **The divisor-shift law.** If d divides n+1 and 4 divides n+d, then n has a solution. The witness is x = (n+d)/4, y = x(n+1)/d, z = nx(n+1)/d. No primality is used.
- **The master identity.** If n(x+y+c) = 4xy and c divides xy, then (x, y, xy/c) is a solution. In product form this is (4x−n)(4y−n) = n(n+4c): every factorization of n(n+4c) into two factors each three mod four yields a solution.
- **The reduction.** Any counterexample has every divisor at least two congruent to one mod twenty four; in particular it is odd, not divisible by three, and one mod twenty four itself. A least counterexample is a prime p ≡ 1 (mod 24).

## What remains

Only primes p ≡ 1 (mod 24). For these the earlier [bounded divisor search](../Proofs/Fractions.lean) still applies. The [independent certificate](../Checks/straus_certificate.py) verifies every prime p ≡ 1 (mod 24) up to one million against the bounded search, with exact rational checks; all 9,732 pass, mostly through the divisor rows r = e, r = ep, r = 2^j x or r = x of the layer d = 4x−p. The rows are pure in the sense that the covering congruences on p are residue classes; a finite union of them covers every integer n ≡ 1 (mod 24) up to three million. The proof that the union covers all integers remains open, since beyond each bound a surviving integer can require a divisor e of (p+d)/4 with e unbounded — the branching obstruction. Existence for every n ≥ 2 therefore remains undecided here, but every undecided n is one mod twenty four, odd, coprime to six, and has no divisor two or three.

The five uniform families and both laws are new to this branch; the reduction theorem is proved from them without hypothesis.
