"""Independent certificate for Proofs/Cover.lean (second method, exact arithmetic).

The Lean module proves, through a kernel enumeration, that every integer one
mod twenty four either carries one of twelve master-family certificates or has
its residue modulo 9240 in a list of thirty six classes. This script re-derives
the same facts from the definitions, without Lean:

1. for every residue r of the period 73920 with r one mod twenty four:
   either some family (a, c) gives positive integer denominators solving
   4/n = 1/x + 1/y + 1/z with exact rational arithmetic at n = r and at
   n = r + 73920 (both lifts of the period), or r mod 9240 is in the residual list;
2. the residual list has 36 distinct classes, all coprime to 9240, and each
   reduces modulo 840 to one of 1, 121, 169, 289, 361, 529;
3. no residual class is solvable by any of the twelve families (so the list is
   exactly the complement, not a superset);
4. every integer 2 <= n < 20000 outside the residual classes is solvable,
   checked directly against the Lean witnesses where a family applies and by
   the branch's own search otherwise.

Run: python3 -B Checks/cover_certificate.py   (exits nonzero on any failure)
"""
from fractions import Fraction
from math import gcd

FAMS = [(3, 5), (3, 11), (7, 1), (7, 2), (7, 4), (7, 5), (7, 10), (7, 20),
        (11, 1), (11, 3), (11, 5), (11, 15)]
RESIDUAL = [1, 169, 289, 361, 529, 841, 961, 1201, 1369, 1681, 1849, 2041, 2209,
            2521, 2641, 2689, 2809, 3361, 3481, 3529, 3721, 4321, 4489, 5041, 5161,
            5329, 5569, 6001, 6169, 6241, 6889, 7561, 7681, 7921, 8089, 8761]
SIX = [1, 121, 169, 289, 361, 529]
M = 73920


def witness(a, c, n):
    """Denominators of the master family (a, c) at n, or None."""
    if n < 2 or (n + a) % 4:
        return None
    x = (n + a) // 4
    num = n * (x + c)
    if num % a or (x * (num // a)) % c:
        return None
    y = num // a
    z = x * y // c
    if min(x, y, z) <= 0:
        return None
    return x, y, z


def solves(n, w):
    """Exact rational check of 4/n = 1/x + 1/y + 1/z."""
    x, y, z = w
    return Fraction(1, x) + Fraction(1, y) + Fraction(1, z) == Fraction(4, n)


def certificate(n):
    return next((w for w in (witness(a, c, n) for a, c in FAMS) if w), None)


def main():
    # 1. the period
    hard = [r for r in range(M) if r % 24 == 1]
    covered = 0
    for r in hard:
        w = certificate(r)
        if w is not None:
            covered += 1
            for n in (r, r + M):
                wn = certificate(n)
                assert wn is not None and solves(n, wn), (r, n)
            assert solves(r, w)
        else:
            assert r % 9240 in RESIDUAL, r
    # 2. the residual list
    assert len(set(RESIDUAL)) == 36
    assert all(gcd(s, 9240) == 1 for s in RESIDUAL)
    assert all(s % 840 in SIX for s in RESIDUAL)
    assert sorted(r for r in hard if certificate(r) is None) == \
        sorted(s + 9240 * j for s in RESIDUAL for j in range(M // 9240))
    # 3. no residual class is covered by any family, at any lift
    for s in RESIDUAL:
        for j in range(M // 9240):
            assert certificate(s + 9240 * j) is None
    # 4. a direct finite sweep below 20000
    def branch_search(n):
        # the bounded divisor search of Checks/test.py, local copy
        for i in range(0, 64):
            x = n // 4 + 1 + i
            w, d = n * x, 4 * x - n
            q, divisors, p = w, [1], 2
            while p * p <= q:
                k = 0
                while q % p == 0:
                    k += 1
                    q //= p
                if k:
                    divisors = [a * p ** j for a in divisors for j in range(2 * k + 1)]
                p += 1
            if q > 1:
                divisors = [a * q ** j for a in divisors for j in range(3)]
            for a in divisors:
                b = w * w // a
                if (a + w) % d == 0 and (b + w) % d == 0:
                    y, z = (a + w) // d, (b + w) // d
                    if 4 * x * y * z == n * (x * y + y * z + z * x):
                        return x, y, z
        return None
    checked = 0
    for n in range(2, 20000):
        if n % 9240 in RESIDUAL:
            continue
        w = certificate(n)
        if w is None:
            w = branch_search(n)
        assert w is not None and solves(n, w), n
        checked += 1
    print(f"Cover certificate: {len(hard)} hard residues at period {M}, "
          f"{covered} covered by the twelve families, "
          f"{len(hard) - covered} residual in 36 classes mod 9240; "
          f"{checked} integers below 20000 outside the residual classes all solvable.")


if __name__ == "__main__":
    main()
