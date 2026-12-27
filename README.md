# Nine mathematical questions

This branch distinguishes an answer to a question from an equivalent test, a written argument and a finite experiment. No claim of nine solutions or of priority is made.

| # | Question | Result |
|---|---|---|
| 1 | [Mahler and powers of 3 and 2](Research/01-Mahler.md) | **Lean verified.** A strict integer criterion on every unbounded observation schedule. Existence of a Z-number is undecided here. |
| 2 | [Distinct distances](Research/02-Distances.md) | **Yes, external result.** A stronger bound has a reported Lean verification. No independent proof here. |
| 3 | [Plane coloring](Research/03-Plane-coloring.md) | Exact value unresolved here. |
| 4 | [Squares on Jordan curves](Research/04-Square-peg.md) | Unresolved here. |
| 5 | [Maximum planar unit pairs](Research/05-Unit-distances.md) | **Written proof of a finite search formula for every n.** The bound is impractically large. Lean checks the abstract decision step only. |
| 6 | [Erdős–Straus](Research/06-Erdos-Straus.md) | Unresolved here. A proposed fixed-width search fails. |
| 7 | [Pascal multiplicity](Research/07-Singmaster.md) | Unresolved here. |
| 8 | [Prime-count barriers](Research/08-Barriers.md) | Unresolved here. |
| 9 | [Five-dimensional kissing number](Research/09-Kissing.md) | Exact value unresolved here. |

## Reproduce

Run in order from the branch root with the pinned Lean 4.33.0-rc2 toolchain and Python 3. Set LEAN_PATH to the current directory.

```powershell
$env:LEAN_PATH = "."
lean -j1 -o Proofs/Mahler.olean Proofs/Mahler.lean
lean -j1 Proofs/Grid.lean
py -3.13 -B Checks/test.py
```

The proof files use only Lean core. [Mahler log](Checks/Mahler.log) and [grid log](Checks/Grid.log) contain the axiom reports. The four Wolfram inputs in [Checks](Checks/) pair with text outputs of the same name. Run each input in a fresh kernel. No experiment is a premise of the Lean proofs.

The prefix output columns are depth, live intervals, zero-width intervals, largest signed width and smallest signed width, using the common scale 2·3^depth. The determinant example reports the matrix size, the two degrees, the number of terms, coefficient norm, leading coefficient in t and eighth-power sum. The fractions calculation uses 99 as a failure sentinel, absent in the recorded run. The diagnostics output lists the five-dimensional count and minimum squared separation, the number of short displacements and surviving color rules, a Pascal count, and the barrier count and odd members in the checked interval.

## Source trail

- [HC-PROOF coherent observation](https://github.com/kyo-oo/HC-PROOF/blob/d2a2c39119b1100a6f01890ce418593f708ecf9c/GSTCoherentCosmology.lean#L233) motivates reconstruction from coherent finite records. [Operator moments and determinants](https://github.com/kyo-oo/HC-PROOF/blob/d2a2c39119b1100a6f01890ce418593f708ecf9c/GSTClassicalHodgeGeometricKrylovMomentDeterminant.lean) motivate testing a finite matrix representation.
- [erdosternary2](https://github.com/kyo-oo/erdosternary2/blob/faec38b136f6c89e9fdbbf031bee726fcd228e5d/InformationGeometryScratch.lean) uses observation widths and comparisons of powers. In question 1 the scale is (2/3)^n and the observed data are successive integer parts.
- [erdos-weak-problems](https://github.com/kyo-oo/erdos-weak-problems/blob/b02d9e0a2855e18f313fc3225b49ffebd5428375/bulldoze/problem261-continuum-tower/Erdos261Tower.lean) supplies the scaled-prefix approach. [Planar witnesses](https://github.com/kyo-oo/erdos-weak-problems/blob/956ba8ab0dd0e7847ae1bdaf49968b8d1db12c4c/problem107-happy-ending/Erdos107.lean) use exact finite coordinate tests.

These are sources of methods. The normalized strict intervals, polynomial penalty, determinant bound and grid argument are new derivations in this branch. No external research theorem was imported to prove them. External links in the research notes document the standing of the questions. In particular the external answer to question 2 is excluded from the repository-only proof count.
