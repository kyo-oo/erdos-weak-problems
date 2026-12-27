# Two bounds for Mahler's strict half intervals

Let Z be the set of positive real x such that the fractional part of (3/2)^i x is strictly below 1/2 for every integer i ≥ 0. Call an integer a occupied when a = floor(x) for some x in Z.

## Local count

For **every** pair of nonnegative integers A and k, the number of occupied integers a in [A, A + 2^k) satisfies

    2^k · count ≤ 3^(k+1) − 2^(k+1).

Equivalently count ≤ 3 (3/2)^k − 2. In particular the fraction occupied is at most 3 (3/4)^k − 2/2^k, uniformly in A. At k = 12 the integer bound is 387 out of 4096. The [Lean statement](../Proofs/Count.lean) is `Nine.Mahler.occupancy`. It uses rational sums of zero-one indicators and proves the second form. Each occupied integer determines a unique real by `reconstruction` in [Mahler.lean](../Proofs/Mahler.lean), since its entire lower cut is determined.

### Proof

Write T(u) = floor((3u+1)/2), tᵢ(a) = T^i(a), wᵢ = (2/3)^i. By the [forced transition](01-Mahler.md), tᵢ(a) must be the integer part at time i. If fᵢ is twice the fractional part, then

    fᵢ₊₁ = (3/2) fᵢ − (tᵢ(a) mod 2),         0 ≤ fᵢ < 1.

Start each a with height H₀(a) = 1. Given height t, set

    L(t) = min(1, 3t/2),      R(t) = max(0, 3t/2 − 1).

Use L for an even integer part and R for an odd one to get the next height. Every actual orbit satisfies fᵢ < Hᵢ(a) by induction. The proof in Lean pulls the strict upper endpoint back to the initial real as wᵢ(tᵢ(a)+Hᵢ(a)/2). Consequently an occupied a always has positive height. Strictness matters at zero.

The identity T(u+2v) = T(u)+3v iterates to

    tₖ(a+2^k v) = tₖ(a) + 3^k v.

The two seeds a and a+2^k therefore use identical branches for k steps. At step k their integer parts differ by the odd number 3^k. Thus their two new heights are L(t) and R(t) in some order. This pairs the two halves of every block of length 2^(k+1), with no alignment requirement on A.

Let Wₖ be the sum of heights on the block of length 2^k starting at A, and Cₖ the number of positive heights. For all t ≥ 0,

    L(t)+R(t) = 3t/2,
    1[L(t)>0]+1[R(t)>0] ≤ 1[t>0]+3t/2.

The second inequality holds because two positive children require 3t/2 > 1. Summing gives Wₖ₊₁ = 3Wₖ/2 and Cₖ₊₁ ≤ Cₖ + 3Wₖ/2. Both start at 1. Induction gives Wₖ = (3/2)^k and Cₖ ≤ 3(3/2)^k − 2. This is `budget`. The occupancy bound follows from the positive-height condition.

## Ordering without knowing either real

For any two such reals x and y with integer parts a < b, write b−a = 2^k(2d+1). Then

    frac(x) < frac(y)  iff  tₖ(a) is even,
    frac(y) < frac(x)  iff  tₖ(a) is odd.

In particular their fractional parts differ. To prove this, use the rational threshold

    q = wₖ(tₖ(a)+1/3) − a = wₖ(tₖ(b)+1/3) − b.

The equality is the same shift formula. For an even tₖ, the upper endpoint at the next time gives frac(x) < q. For an odd tₖ, the lower endpoint gives frac(x) ≥ q. The two parities are opposite. Lean expresses strict order using a rational separator. See [Order.lean](../Proofs/Order.lean), theorem `fractional_order`.

## What the computations check

[Direct enumeration](../Checks/order.wl) intersects the exact intervals for seeds 0 through 4095 at times 0 through 12. There were 201 nonempty intervals and 20,100 pairs. All were separated in the predicted order. [Grouped heights](../Checks/heights.wl) independently propagates equal heights with integer multiplicities. Its output columns are depth, positive heights, exact mass check, and the integer upper bound. At depth 80 it counts 189,637,916,531,861 positive heights. Neither procedure supplies an infinite orbit.

These proofs combine [the three source methods](../Inventory/README.md) by deriving the new transition directly. No claim about priority or existence of a Z-number follows.
