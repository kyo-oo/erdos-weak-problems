# 6. Four over n

For each n ≥ 2, do there exist positive integers x, y, z with 4/n = 1/x + 1/y + 1/z? Repetitions are allowed.

**Unresolved here.** [Problem statement and literature](https://erdosproblems.ai/problems/242).

For the exact arithmetic calculation let d = 4x−n and w = nx. Positivity requires d > 0. Clearing denominators gives

    (dy−w)(dz−w) = w².

Both factors must be positive because d/w = 1/y+1/z exceeds each summand. A positive divisor r of w² gives a solution for this x exactly when r+w and w²/r+w are both divisible by d. Thus checking divisors accounts for every possible y and z at fixed x.

A proposed uniform rule taking x among the first fourteen integers strictly above n/4 fails. [Wolfram](../Checks/fractions.wl) found the first successful offset 14, counted from zero, at n = 118801. The negative tests at offsets 0 through 13 can be replayed by [the independent integer check](../Checks/test.py). Larger first denominators remain possible. This is a falsification of the shortcut only.
