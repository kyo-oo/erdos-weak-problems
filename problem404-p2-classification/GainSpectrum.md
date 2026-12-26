# Which extra exponents occur in sums of distinct factorials?

For a positive integer $a$, consider all finite sums starting with $a!$ followed by distinct factorials with larger indices. Write $f(a,2)$ for the maximum exponent of 2 dividing such a sum when the maximum exists. The **gain** is $g=f(a,2)-v_2(a!)$.

## Initial spectrum

[GainThrough130.lean](GainThrough130.lean) proves the following result in Lean core.

> For $0\le g\le130$, the gain occurs at some positive starting integer if and only if $g=0$, $g=3$, or $6\le g\le130$. For every admissible $g$ and every $n\ge0$, some $n<a\le n+2^{g+1}$ has that exact gain.

The cap of 130 applies only to the gain. The proof quantifies over every finite strictly increasing list of indices above the start, with no limit on the largest factorial. It proves infinitely many starts at each admissible level. The exclusions 1, 2, 4 and 5 apply to every start.

[GainValues.lean](GainValues.lean) gives one absolute maximum for each gain from 6 to 130. For example,

$$
f(5910,2)=6008,\qquad f(48034,2)=48153,\qquad f(30766,2)=30888.
$$

For each gain in this range, the corresponding five-case file records a residue and a witness list of offsets. For instance [class_130](Gain126to130.lean) proves $f(a,2)=v_2(a!)+130$ at every $a\equiv30766\pmod{2^{131}}$. Add each listed offset to $a$ and include $a!$ itself to obtain an attaining sum.

## Why the upper bound is unconditional

Divide a candidate sum by $a!$. Its possible terms after the initial 1 are the repository's products $P_i(a)=(a+1)\cdots(a+i)$. If the partial total is $x$, the next offset is $j+1$ and the target modulus is $M$, every future product is a multiple of $P_{j+1}(a)$. Thus a branch is impossible whenever $\gcd(M,P_{j+1}(a))$ does not divide $x$.

[GainKernel.lean](GainKernel.lean) proves this rejection rule for arbitrary extensions and checks both choices at the next offset. Exhausting the counter never counts as a rejection. An explicit witness reaches level $g$, and the rejection tree rules out $g+1$. The congruence for each product transfers both statements to the whole progression. The small-gain exclusions use an exhaustive residue check modulo 64 plus low-order obstructions.

## Arbitrary levels

[GainDecision.lean](GainDecision.lean) proves that the Boolean test **occurs** decides existence of a positive start with any specified finite gain. The proof uses a cutoff of $2k+1$ steps for divisibility by $2^k$ after normalization. Each consecutive pair contributes a factor of two. Testing all starting residues is finite and can be expensive. The initial spectrum uses explicit certificates to avoid a sweep over large moduli.

This does not show that every gain beyond 130 occurs, that all positive starts have a finite maximum, or that an infinite chain exists. The [Erdős #404 record](https://erdosproblems.ai/wiki/problems/factorials_binomials/E0404) and [Kitamura's exact table](https://github.com/KitaKen1/erdos-404-p2-landscape/blob/main/data/p2_exact_table_1_256.csv) are comparison sources. None of their results is used as a Lean premise.

## Checking

Run **python check_gains.py** in this folder with the repository toolchain installed. The script checks ObstructionFamilies first, then every new module in dependency order. [GainAudit.lean](GainAudit.lean) prints the axiom dependencies for the main results and 250 specific claims. The proofs use no Mathlib dependency, native decision shortcut or custom axiom.
