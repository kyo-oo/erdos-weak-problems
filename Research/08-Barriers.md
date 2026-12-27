# 8. Barriers for the distinct prime count

Are there infinitely many n ≥ 1 for which m+ω(m) ≤ n for every positive m < n? Here ω counts distinct prime factors.

**Unresolved here.** The [problem record](https://erdosproblems.ai/problems/413) asks for an infinite sequence.

An earlier [Lean classification](https://github.com/kyo-oo/erdos-weak-problems/blob/53b03307f67fd7d53705b1db1c8286cf0e413712/problem413-omega-champions/OddBarriers.lean#L271) eliminates odd n above 129. The full question therefore turns on even n. Testing m = n−1 forces n−1 to be a prime power once n > 2. The remaining tests must be met simultaneously. Isolated successes, even a large finite table, cannot establish that this happens infinitely often. [Wolfram](../Checks/diagnostics.wl) checks a running maximum through 50,000 as a consistency check only.
