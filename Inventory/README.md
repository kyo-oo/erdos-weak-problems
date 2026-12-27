# Branch inventory and source checks

The snapshot contains all 338 branch tips fetched from the three repositories before this revision. The exact branches and commits are in [tips.tsv](tips.tsv). The research branch itself is indexed at commit 27d8440. The next commit naturally changes that branch. The inventory excludes earlier versions found only in history, tags without a branch, untracked files and separate submodule repositories.

| Repository | Branch tips | Lean path occurrences across tips | Distinct paths | Distinct contents |
|---|---:|---:|---:|---:|
| HC-PROOF | 116 | 48,565 | 1,638 | 2,466 |
| erdosternary2 | 127 | 113,041 | 1,548 | 1,586 |
| erdos-weak-problems | 95 | 93,640 | 3,437 | 3,348 |
| Combined, deduplicating content across repositories | 338 | 255,246 | 6,623 repository/path pairs | 5,416 |

Four tips contain no Lean files. Reading the distinct contents covered 84,563,657 bytes. The line scanner recorded 111,297 entries including imports, 70,742 theorem lines and 1,134 lemma lines. There were 408 occurrences of `sorry`, six of `admit` and two of `axiom` spread over 44 contents. An occurrence is a review flag. The lexical scanner can miss syntax or match irrelevant text and does not check dependencies. Only the local proofs in the rebuild logs were replayed for this revision.

## Reproduce the map

Use local copies of the named repositories with the pinned objects available. Example with sibling checkouts in ../src and output in ../index.

```
python Inventory/index.py ../src ../index Inventory/tips.tsv
python Inventory/routes.py ../src ../index
```

The first program checks object IDs as it walks the Git trees, then records the files, declarations and review flags. Tip IDs are zero-based data row numbers of tips.tsv. Join sizes.tsv and files.tsv to tips.tsv by these IDs. Each files.tsv row identifies one repository, path and Git blob with its list of tips. Join blobs.tsv, declarations.tsv, flags.tsv and matches.tsv using the blob ID. Line numbers start at one. Use git cat-file blob with the ID in the corresponding checkout to read the exact text.

The second program scans the text of every distinct Lean file for the nine sets of expressions printed in the script, including comments. Counts below refer to distinct matching contents, including duplicates across different versions if their bytes differ. They are navigation aids. A zero count cannot exclude a proof written with different terminology.

## Results of the source check

| # | Matches | What the inspected material supplies |
|---|---:|---|
| 1 | 75 | Coherent reconstruction in GSTCoherentCosmology (1ecb8c7c), affine residue preservation in GSTFourPowerAffinePrefixIsometry (51408bed), and scaled prefixes in Erdos261Tower (5460ff2a). The new proof uses the parity lift T(u+2v) = T(u)+3v and reconstructs strict endpoints. The older worldtrace_mahler_kill_all (0eb012d3) takes MahlerSharp and a compression hypothesis and concludes a base-three digit statement for 4^K. It cannot be used as a decision about Z-numbers. |
| 2 | 1 | FC/Geometry/Metric (03f14fd5) defines distance multiplicities and counts pairs by class. It supplies no bound of the requested exponent for the number of classes. |
| 3 | 0 | No direct text match. The attempted six-color test in the notes concerns a prescribed rule on a lattice. |
| 4 | 0 | No direct text match. A reconstruction by limits would still require a positive separation between vertices. |
| 5 | 4 | The metric file proves the upper bound n choose 2. Two other hits concern matrix units. The local Grid proof requires the hypotheses spelled out in the written argument. |
| 6 | 7 | Erdos306 (33edb439) checks cleared Egyptian fraction identities. The local Fractions proof uses a product identity with a bounded search in x and r. It does not supply a witness for every n. |
| 7 | 118 | The search includes binomial expansions and Pascal matrices. Having a coefficient as a multiplicity is different from bounding how often a given coefficient occurs. |
| 8 | 4 | Erdos413 (33b87e6c) implements finite windows. OddBarriers (77a80266) classifies the odd cases above 1. Infinitely many even cases remain necessary. |
| 9 | 121 | Broad unit-sphere matches include the sphere in three coordinates. No hit for kissing, sphere packing or spherical code established a five-dimensional upper bound. |

The hashes in parentheses are Git blob prefixes. The source files motivate the constructions. They are not imported as proof dependencies. The specific definitions in the new Lean files are proved from Lean core.
