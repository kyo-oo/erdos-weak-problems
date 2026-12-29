"""Independent certificate for Proofs/Stage2.lean (second method, exact arithmetic).

The Lean module proves, through a kernel enumeration, that every lift
r = s + 9240*i (i < 13) of the thirty six residual classes s modulo 9240 either
carries a certificate for one of twelve master families (in their odd-layer
form) or lies in a list of 369 classes modulo 120120, and concludes that every
n at least two outside those 369 classes is solvable. This script re-derives
the same facts from the definitions, without Lean:

1. the 468 lifts: for each, either some family satisfies the odd-layer
   conditions at the lift and the full master witness solves the equation at
   both lifts r and r + 120120 of the period, or the lift is in the list;
2. the list has 369 distinct classes, all reducing modulo 9240 to one of the
   thirty six, and no family covers a listed lift;
3. no listed lift is solved by any of the twelve families at any integer in
   the class below twice the period (the list is exact for these families);
4. every integer n < 240240 with n one mod twenty four and n outside the
   list is solved by the first-stage or the second-stage families.

Run: python3 -B Checks/stage2_certificate.py   (exits nonzero on any failure)
"""
from fractions import Fraction

import cover_certificate as c1

FAMS2 = [(39, 5), (7, 13), (91, 5), (11, 13), (11, 39), (39, 11),
         (11, 65), (11, 195), (195, 11), (143, 7), (143, 21), (7, 143)]
P = 120120


def read_list():
    """The 369 classes, read from the Lean source so the two cannot drift."""
    text = open("Proofs/Stage2.lean", encoding="utf8").read()
    start = text.index("def residualClasses2 : List Nat :=")
    body = text[text.index(":=", start) + 2:text.index("]", start)]
    return [int(t) for t in body.replace(",", " ").replace("[", " ").split()]


def valid2(a, c, r):
    return (a % 4 == 3 and c % 2 == 1 and P % (4 * a) == 0 and P % (a * c) == 0
            and (r + a) % 4 == 0
            and (r * (r + a + 4 * c)) % (4 * a) == 0
            and (r * (r + a) * (r + a + 4 * c)) % (a * c) == 0)


def family(a, c, n):
    return c1.witness(a, c, n)


def main():
    residual2 = read_list()
    # 1. the lifts
    lifts = [r for r in range(P) if r % 9240 in c1.RESIDUAL]
    assert len(lifts) == 468 and all(r % 24 == 1 for r in lifts)
    covered = 0
    for r in lifts:
        w = next((w for w in (family(a, c, r) for a, c in FAMS2 if valid2(a, c, r))
                  if w), None)
        if w is not None:
            covered += 1
            assert c1.solves(r, w), r
            for n in (r + P, r + 2 * P):
                wn = next((w for w in (family(a, c, n) for a, c in FAMS2 if valid2(a, c, r))
                           if w), None)
                assert wn is not None and c1.solves(n, wn), (r, n)
        else:
            assert r in residual2, r
    # 2. the list
    assert len(residual2) == len(set(residual2)) == 369
    assert all(s % 9240 in c1.RESIDUAL for s in residual2)
    assert sorted(r for r in lifts if not any(valid2(a, c, r) for a, c in FAMS2)) == \
        sorted(residual2)
    # 3. exactness for the twelve families
    for s in residual2:
        for n in (s, s + P):
            assert all(family(a, c, n) is None for a, c in FAMS2), n
    # 4. a direct finite sweep over two periods, on the hard class one mod
    #    twenty four, where the two covers act through the master families
    checked = 0
    for n in range(2, 2 * P):
        if n % 24 != 1 or n % P in residual2:
            continue
        w = c1.certificate(n)
        if w is None:
            w = next((w for w in (family(a, c, n) for a, c in FAMS2) if w), None)
        assert w is not None and c1.solves(n, w), n
        checked += 1
    print(f"Stage2 certificate: {len(lifts)} lifts of the 36 classes modulo {P}, "
          f"{covered} covered by the twelve families, "
          f"{len(residual2)} residual classes; "
          f"{checked} integers one mod twenty four below {2 * P} outside the classes all solved.")


if __name__ == "__main__":
    main()
