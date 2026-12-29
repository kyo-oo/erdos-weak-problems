"""Independent certificate for Proofs/Stage2.lean (second method, exact arithmetic).

The Lean module proves, through a kernel enumeration, that every lift
r = s + 9240*i (i < 13) of the thirty six residual classes s modulo 9240 either
carries a certificate for one of twenty families (a, c', j) or lies in a list
of 297 classes modulo 120120, and concludes that every n at least two outside
those 297 classes is solvable. The certificate of a family at r, with
c = 2^j * c' and K = (j + 5) // 2, is

    4a | 120120,  c' | 120120,  2^K | 120120,
    (r + a) % 2^K == 0,  (r + 4c) % a == 0,  (r * (r + a)) % c' == 0,

which are the hypotheses of the unified layer law at n = r. This script
re-derives the facts from the definitions, without Lean, reading the family
list and the class list from the Lean source so the two cannot drift:

1. the 468 lifts: for each, either some family satisfies its certificate at
   the lift and the full master witness (all three original conditions) solves
   the equation at both lifts r and r + 120120 of the period, or the lift is
   in the list;
2. the list has 297 distinct classes, all reducing modulo 9240 to one of the
   thirty six, and no family covers a listed lift;
3. no listed lift is solved by any of the twenty families at either lift of
   the period (the list is exact for these families);
4. every integer n < 240240 with n one mod twenty four and n outside the
   list is solved by the first-stage families or the second-stage families.

Run: python3 -B Checks/stage2_certificate.py   (exits nonzero on any failure)
"""
import re

import cover_certificate as c1

P = 120120


def read_lean():
    text = open("Proofs/Stage2.lean", encoding="utf8").read()
    fam_start = text.index("def fams2 : List (Nat × Nat × Nat) :=")
    fam_body = text[text.index("[", fam_start):text.index("]", fam_start)]
    fams = [tuple(int(x) for x in t.split(",")) for t in re.findall(r"\((\d+, \d+, \d+)\)", fam_body)]
    cls_start = text.index("def residualClasses2 : List Nat :=")
    cls_body = text[text.index("[", cls_start):text.index("]", cls_start)]
    classes = [int(t) for t in cls_body.replace(",", " ").replace("[", "").split()]
    return fams, classes


def valid(a, cp, j, r):
    K = (j + 5) // 2
    c = 2 ** j * cp
    return (cp % 2 == 1 and P % (4 * a) == 0 and P % cp == 0 and P % (2 ** K) == 0
            and (r + a) % (2 ** K) == 0 and (r + 4 * c) % a == 0
            and (r * (r + a)) % cp == 0)


def master(a, c, n):
    """Full master witness: all three original conditions, then the denominators."""
    if (n + a) % 4 or (n * (n + a + 4 * c)) % (4 * a) or (n * (n + a) * (n + a + 4 * c)) % (16 * a * c):
        return None
    return c1.witness(a, c, n)


def solve2(fams, n):
    """A second-stage witness at n: a family whose certificate holds at n mod P."""
    r = n % P
    for a, cp, j in fams:
        if valid(a, cp, j, r):
            w = master(a, 2 ** j * cp, n)
            if w is not None:
                return w
    return None


def main():
    fams, residual2 = read_lean()
    # 1. the lifts
    lifts = [r for r in range(P) if r % 9240 in c1.RESIDUAL]
    assert len(lifts) == 468 and all(r % 24 == 1 for r in lifts)
    covered = 0
    for r in lifts:
        w = solve2(fams, r)
        if w is not None:
            covered += 1
            assert c1.solves(r, w), r
            for n in (r + P, r + 2 * P):
                wn = solve2(fams, n)
                assert wn is not None and c1.solves(n, wn), (r, n)
        else:
            assert r in residual2, r
    # 2. the list
    assert len(residual2) == len(set(residual2)) == 297
    assert all(s % 9240 in c1.RESIDUAL for s in residual2)
    assert sorted(r for r in lifts if solve2(fams, r) is None) == sorted(residual2)
    # 3. exactness for the twenty families
    for s in residual2:
        assert all(not valid(a, cp, j, s) for a, cp, j in fams), s
    # 4. a direct finite sweep over two periods, on the hard class one mod
    #    twenty four, where the two covers act through the master families
    checked = 0
    for n in range(2, 2 * P):
        if n % 24 != 1 or n % P in residual2:
            continue
        w = c1.certificate(n)
        if w is None:
            w = solve2(fams, n)
        assert w is not None and c1.solves(n, w), n
        checked += 1
    print(f"Stage2 certificate: {len(lifts)} lifts of the 36 classes modulo {P}, "
          f"{covered} covered by {len(fams)} families, "
          f"{len(residual2)} residual classes; "
          f"{checked} integers one mod twenty four below {2 * P} outside the classes all solved.")


if __name__ == "__main__":
    main()
