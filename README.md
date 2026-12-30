# Nine mathematical questions

**The strongest new result is a uniform bound on the number of possible Mahler Z-number integer parts in every interval of consecutive integers of length 2^k.** The bound is 3·(3/2)^k − 2. The [counting and ordering proofs](Research/01-Counting.md) are checked in Lean. Existence remains undecided here.

The [source map](Inventory/README.md) records all 338 branch tips across the three repositories and explains the relevance of the matches. The index covers 5,416 distinct Lean file contents. Only the proof modules in this branch were rebuilt.

| # | Question | Result |
|---|---|---|
| 1 | [Mahler and powers of 3 and 2](Research/01-Mahler.md) | **Lean verified.** [Local count and fractional order](Research/01-Counting.md), plus an integer criterion on any unbounded observation schedule. |
| 2 | [Distinct distances](Research/02-Distances.md) | No proof from the three repositories here. |
| 3 | [Plane coloring](Research/03-Plane-coloring.md) | Exact value unresolved here. |
| 4 | [Squares on Jordan curves](Research/04-Square-peg.md) | Unresolved here. |
| 5 | [Maximum planar unit pairs](Research/05-Unit-distances.md) | **Written proof of a finite search formula for every n.** The bound is impractically large. Lean checks the abstract decision step only. |
| 6 | [Erdős–Straus](Research/06-Erdos-Straus.md) | **Reduction proved in Lean.** [Uniform families and new laws](Proofs/Straus.lean) cut the question to primes one mod twenty four, prove a least counterexample prime, and forbid self-covering rows; every such prime up to a million is [certified](Checks/straus_certificate.py). The [uniform cover](Proofs/Cover.lean) solves every n ≥ 2 whose residue modulo 9240 avoids 36 explicit classes, in particular every n outside 1, 121, 169, 289, 361, 529 modulo 840; the [second-stage cover](Proofs/Stage2.lean) refines the 36 classes by the prime 13 and solves every n ≥ 2 outside 297 classes modulo 120120, and the [third-stage cover](Proofs/Stage3.lean) adds the prime 17 and solves every n ≥ 2 outside 3324 classes modulo 2042040, and the [fourth-stage cover](Proofs/Stage4.lean) adds the prime 19 through face progressions and solves every n ≥ 2 outside 45115 indices modulo 38798760; the [face law](Proofs/Faces.lean) then adds the primes 23 to 109 one per stage ([Stage5](Proofs/Stage5.lean) to Stage25) with no enumeration of indices, so that a least counterexample is a prime one mod twenty four whose index has an allowed residue modulo every prime from 13 to 109 — 1.625 percent of the integers one mod twenty four ([certificate](Checks/stages_certificate.py)); the [density law](Proofs/Density.lean) proves that a period of the fourth stage holds exactly 45115 undecided integers, 0.116 percent of all integers whose layer p + 4 has no prime divisor three mod four ([combined laws](Proofs/Laws.lean)). The [congruent divisor law](Proofs/Laws.lean) and the [odd layer law](Proofs/Laws.lean) turn a divisor of n + 4c in one residue class into a solution for every layer dividing 36 and for every odd layer; the [unified layer law](Proofs/Laws.lean) extends this to every layer c = 2^j·c′ with c′ odd, and the divisor layer law to every layer dividing (n + a)/4. |
| 7 | [Pascal multiplicity](Research/07-Singmaster.md) | Unresolved here. |
| 8 | [Prime-count barriers](Research/08-Barriers.md) | Unresolved here. |
| 9 | [Five-dimensional kissing number](Research/09-Kissing.md) | Exact value unresolved here. |

## Reproduce

Run from the branch root with the pinned Lean 4.33.0-rc2 toolchain and Python 3. The rebuild uses a fresh directory with no prebuilt project objects.

```powershell
py -3.13 Checks/rebuild.py
py -3.13 -B Checks/test.py
```

The proof modules use Lean core. The logs in [Checks](Checks/) report the axiom dependencies of the proof modules. The Wolfram inputs have text outputs of the same name. Run each input in a fresh kernel. The [counting note](Research/01-Counting.md) explains the height and order checks. No computational output is assumed in a proof.

The prefix output columns are depth, live intervals, zero-width intervals, largest signed width and smallest signed width, using the common scale 2·3^depth. The determinant example reports the matrix size, the two degrees, the number of terms, coefficient norm, leading coefficient in t and eighth-power sum. The fractions calculation uses 99 as a failure sentinel, absent in the recorded run. The diagnostics output lists the five-dimensional count and minimum squared separation, the number of short displacements and surviving color rules, a Pascal count, and the barrier count and odd members in the checked interval.

## Source trail

- [HC-PROOF coherent observation](https://github.com/kyo-oo/HC-PROOF/blob/d2a2c39119b1100a6f01890ce418593f708ecf9c/GSTCoherentCosmology.lean#L233) motivates reconstruction from coherent finite records. [Operator moments and determinants](https://github.com/kyo-oo/HC-PROOF/blob/d2a2c39119b1100a6f01890ce418593f708ecf9c/GSTClassicalHodgeGeometricKrylovMomentDeterminant.lean) motivate testing a finite matrix representation.
- [erdosternary2](https://github.com/kyo-oo/erdosternary2/blob/faec38b136f6c89e9fdbbf031bee726fcd228e5d/InformationGeometryScratch.lean) uses observation widths and comparisons of powers. In question 1 the scale is (2/3)^n and the observed data are successive integer parts.
- [erdos-weak-problems](https://github.com/kyo-oo/erdos-weak-problems/blob/b02d9e0a2855e18f313fc3225b49ffebd5428375/bulldoze/problem261-continuum-tower/Erdos261Tower.lean) supplies the scaled-prefix approach. [Planar witnesses](https://github.com/kyo-oo/erdos-weak-problems/blob/956ba8ab0dd0e7847ae1bdaf49968b8d1db12c4c/problem107-happy-ending/Erdos107.lean) use exact finite coordinate tests.

- [Affine prefix isometry](https://github.com/kyo-oo/erdosternary2/blob/5b89aa5131599a091fdbd42e885690c2d457a09e/GSTFourPowerAffinePrefixIsometry.lean) motivates comparing equal residue prefixes. The corresponding integer lift and odd difference are proved directly in [Order.lean](Proofs/Order.lean).

These are sources of methods. The proof modules derive the new statements locally, with no outside research theorems as premises.
