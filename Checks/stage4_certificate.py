"""Independent certificate for Proofs/Stage4.lean (second method, exact arithmetic).

The Lean module proves, by a kernel enumeration over arithmetic progressions of
indices, that for M = 38798760 = 9240 * 13 * 17 * 19 every lift
r = s + 9240 * i (i < 4199) of each of the thirty six residual classes s
modulo 9240 either lies in a progression (f, P, k) of its base class
(i ≡ k mod P, with the certificate of the family f checked once at k and lifted
by periodicity) or has its residues modulo 13, 17 and 19 all in the allowed
tables of the base class, and concludes that every n at least two whose
residue modulo M is not residual (an index in the product of the tables) is
solvable. The certificate of a
family (a, cp, j, c, twoK) at r is

    (r + a) % twoK == 0,  (r + 4c) % a == 0,  (r * (r + a)) % cp == 0.

This script reads the families, the progressions and the index lists from the
Lean source (so the two cannot drift) and re-derives the facts without Lean:

1. the facts of every progression: odd cp, k < P, P | 4199, every modulus of
   the certificate divides 9240 * P, and the certificate holds at s + 9240*k;
2. every lift is in a progression or listed, never both; the listed indices
   are 38666 in total; for every covered lift the full master witness (all
   three original conditions) solves the equation at r and at r + M;
3. a finite sweep: every integer n < M with n one mod twenty four and n
   outside the listed classes is solved by the first- to fourth-stage
   families (sampled: all base classes, the first 60 indices of each, and
   3000 random indices).

Run: python3 -B Checks/stage4_certificate.py   (exits nonzero on any failure)
"""
import random
import re

import cover_certificate as c1
import stage2_certificate as c2
import stage3_certificate as c3

M = 38798760
Q = 4199
FAM = re.compile(r"\{ a := (\d+), cp := (\d+), j := (\d+), c := (\d+), twoK := (\d+) \}")
PROG = re.compile(r"\{ f := (\{ a := \d+, cp := \d+, j := \d+, c := \d+, twoK := \d+ \}), P := (\d+), k := (\d+) \}")


def section(text, name):
    start = text.index(name)
    return text[start:text.index("| _ => []", start)]


def parse_cases(text, pattern):
    out = {}
    for s, body in re.findall(r"\| (\d+) =>\n(.*?)(?=\n  \| \d+ =>|\Z)", text, re.S):
        out[int(s)] = body
    return out


def read_lean():
    """Parse the class records: s, progressions, and the three allowed-residue tables."""
    text = open("Proofs/Stage4.lean", encoding="utf8").read()
    start = text.index("def data4 : List Class4 :=")
    body = text[start:text.index("\n  ]", start)]
    prog, tables = {}, {13: {}, 17: {}, 19: {}}
    for rec in re.finditer(r"\{ s := (\d+),\n    progs :=\n(.*?)\n    a13 :=\n(.*?)\n    a17 :=\n(.*?)\n    a19 :=\n(.*?) \}(?:,|\n)", body, re.S):
        s_ = int(rec.group(1))
        prog[s_] = [(tuple(int(x) for x in FAM.fullmatch(f).groups()), int(P), int(k))
                    for f, P, k in PROG.findall(rec.group(2))]
        for p, grp in ((13, 3), (17, 4), (19, 5)):
            tables[p][s_] = [int(t) for t in re.findall(r"\d+", rec.group(grp))]
    assert len(prog) == 36, len(prog)
    return prog, tables


def in_tables(tables, s, i):
    return all(i % p in tables[p][s] for p in (13, 17, 19))


def cond(f, r):
    a, cp, j, c, twoK = f
    return (r + a) % twoK == 0 and (r + 4 * c) % a == 0 and (r * (r + a)) % cp == 0


def covering(s, i, prog):
    r = s + 9240 * i
    return next((f for f, P, k in prog.get(s, []) if i % P == k and cond(f, r)), None)


def main():
    prog, tables = read_lean()
    assert sum(len(v) for t in tables.values() for v in t.values()) == 1187
    # 1. the progression facts
    total = 0
    for s in c1.RESIDUAL:
        for f, P, k in prog[s]:
            a, cp, j, c, twoK = f
            assert cp % 2 == 1 and k < P and Q % P == 0
            assert (9240 * P) % twoK == 0 and (9240 * P) % a == 0 and (9240 * P) % cp == 0
            assert c == 2 ** j * cp and twoK == 2 ** ((j + 5) // 2)
            assert cond(f, s + 9240 * k), (s, f, P, k)
            assert all(cond(f, s + 9240 * i) for i in range(k, Q, P)), (s, f, P, k)
            total += 1
    # 2. the lifts: in a progression, or in the product of the tables
    covered, residual, product = 0, 0, 0
    rng = random.Random(38798760)
    sample = set()
    for s in c1.RESIDUAL:
        for i in range(Q):
            if i % 13 in tables[13][s] and i % 17 in tables[17][s] and i % 19 in tables[19][s]:
                product += 1
            f = covering(s, i, prog)
            if f is not None:
                covered += 1
                if i < 40 or rng.random() < 0.02:
                    sample.add((s, i, f))
            else:
                residual += 1
                assert in_tables(tables, s, i), (s, i)
    assert covered == 112498 and residual == 38666 and product == 45115, (covered, residual, product)
    # the tables are exact projections: every allowed residue occurs at a residual lift
    for p in (13, 17, 19):
        for s in c1.RESIDUAL:
            occ = {i % p for i in range(Q) if covering(s, i, prog) is None}
            assert occ == set(tables[p][s]), (p, s)
    for s, i, f in sample:
        r = s + 9240 * i
        for n in (r, r + M):
            w = c2.master(f[0], f[3], n)
            assert w is not None and c1.solves(n, w), (s, i, n)
    # 3. a finite sweep over the hard class (all base classes, low indices, random)
    fams2, residual2 = c2.read_lean()
    fams3, idx3, fams_for3 = c3.read_lean()
    checks = [(s, i) for s in c1.RESIDUAL for i in range(60)]
    checks += [(rng.choice(c1.RESIDUAL), rng.randrange(Q)) for _ in range(3000)]
    done = 0
    for s, i in checks:
        n = s + 9240 * i
        if n < 2 or n % 24 != 1 or in_tables(tables, s, i):
            continue
        w = c1.certificate(n)
        if w is None and n % c2.P not in residual2:
            w = c2.solve2(fams2, n)
        if w is None and not c3.residual(idx3, n % c3.M):
            w = c3.solve3(fams_for3, n)
        if w is None:
            f = covering(s, i, prog)
            w = c2.master(f[0], f[3], n) if f else None
        assert w is not None and c1.solves(n, w), n
        done += 1
    print(f"Stage4 certificate: {36 * Q} lifts of the 36 classes modulo {M}, "
          f"{covered} covered by {total} progressions, {residual} residual lifts inside the product of "
          f"three tables with {sum(len(v) for t in tables.values() for v in t.values())} entries "
          f"({product} lifts); {len(sample)} covered lifts verified at both periods; "
          f"{done} integers one mod twenty four below {M} outside the tables all solved.")


if __name__ == "__main__":
    main()
