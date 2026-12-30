"""Independent certificate for Proofs/Stage4Data.lean and Proofs/Stage4.lean (exact arithmetic).

The Lean modules prove, by a kernel enumeration over arithmetic progressions of
indices, that for M = 38798760 = 9240 * 13 * 17 * 19 every lift
r = s + 9240 * i (i < 4199) of each of the thirty six residual classes s
modulo 9240 either lies in a progression (f, P, k) of its base class
(i ≡ k mod P, with the certificate of the family f checked once at k and lifted
by periodicity) or has its residues modulo 13, 17 and 19 all in the allowed
tables of the base class, and conclude that every n at least two whose
residue modulo M is not residual (no record of its base class puts its index in
all three tables) is solvable. The certificate of a family (a, cp, j, c, twoK)
at r is

    (r + a) % twoK == 0,  (r + 4c) % a == 0,  (r * (r + a)) % cp == 0.

Per base class the progressions are grouped by the residue of the index modulo
19, 17 and 13: a lift with index i is tested only against the progressions of
the groups i % 19, i % 17 and i % 13, which is sound because every progression
of a group for residue t has a period divisible by the prime and k ≡ t.

This script reads the records from the Lean source (so the two cannot drift)
and re-derives the facts without Lean:

1. the records: one per residual class modulo 9240, with 13, 17 and 19 groups;
   the facts of every progression: positive a and cp, odd cp, k < P, P | 4199,
   every modulus of the certificate divides 9240 * P, the certificate holds at
   s + 9240*k and along the whole progression, and the group placement holds;
2. every lift is in a progression or in the product of the tables; the counts
   are 112498 covered and 38666 residual lifts inside a product of 45115 lifts;
   the tables are exact projections of the residual lifts; for covered lifts
   the full master witness (all three original conditions) solves the equation
   at r and at r + M;
3. a finite sweep: every integer n < 2M with n one mod twenty four whose index
   is outside the tables of its base class is solved by the first- to
   fourth-stage families.

Run: python3 -B Checks/stage4_certificate.py   (exits nonzero on any failure)
"""
import random
import re

import cover_certificate as c1
import stage2_certificate as c2
import stage3_certificate as c3

M = 38798760
Q = 4199
PROG = re.compile(r"\{ f := \{ a := (\d+), cp := (\d+), j := (\d+), c := (\d+), twoK := (\d+) \}, P := (\d+), k := (\d+) \}")


def balanced(text, start, open_c="[", close_c="]"):
    """The substring from text[start] up to the matching closing bracket."""
    assert text[start] == open_c
    depth = 0
    for i in range(start, len(text)):
        if text[i] == open_c:
            depth += 1
        elif text[i] == close_c:
            depth -= 1
            if depth == 0:
                return text[start:i + 1]
    raise ValueError("unbalanced")


def parse_groups(text):
    """A literal of type List (List Prog4): a list of groups of (a, cp, j, c, twoK, P, k)."""
    inner = text[1:-1]
    groups, pos = [], 0
    while True:
        j = inner.find("[", pos)
        if j < 0:
            return groups
        g = balanced(inner, j)
        groups.append([tuple(int(x) for x in m.groups()) for m in PROG.finditer(g)])
        pos = j + len(g)


def read_lean():
    """Parse the thirty six class records: s, the groups g13/g17/g19, the tables a13/a17/a19."""
    text = open("Proofs/Stage4Data.lean", encoding="utf8").read()
    starts = [m.end() for m in re.finditer(r"^def class(\d+) : Class4 :=\n", text, re.M)]
    assert len(starts) == 36, len(starts)
    bodies = []
    for start in starts:
        while text[start].isspace():
            start += 1
        bodies.append(balanced(text, start, "{", "}"))
    listed = re.search(r"^def data4 : List Class4 :=\n  \[(.*)\]$", text, re.M).group(1)
    assert listed.split(", ") == [f"class{k}" for k in range(36)]
    records = {}
    for body in bodies:
        s = int(re.match(r"\{ s := (\d+),", body).group(1))
        fields = {}
        for field in ("g13", "g17", "g19", "a13", "a17", "a19"):
            k = body.index(field + " :=") + len(field) + 3
            while body[k].isspace():
                k += 1
            fields[field] = balanced(body, k)
        groups = {13: parse_groups(fields["g13"]), 17: parse_groups(fields["g17"]), 19: parse_groups(fields["g19"])}
        tables = {13: [int(t) for t in re.findall(r"\d+", fields["a13"])],
                  17: [int(t) for t in re.findall(r"\d+", fields["a17"])],
                  19: [int(t) for t in re.findall(r"\d+", fields["a19"])]}
        assert s not in records
        records[s] = (groups, tables)
    return records


def covering(s, i, groups):
    """The progression covering index i of class s, searched exactly as the Lean enumeration does."""
    for q in (19, 17, 13):
        for prog in groups[q][i % q]:
            if i % prog[5] == prog[6]:
                return prog
    return None


def in_tables(tables, i):
    return all(i % q in tables[q] for q in (13, 17, 19))


def cond(f, r):
    a, cp, j, c, twoK = f
    return (r + a) % twoK == 0 and (r + 4 * c) % a == 0 and (r * (r + a)) % cp == 0


def main():
    records = read_lean()
    assert sorted(records) == sorted(c1.RESIDUAL)
    # 1. the records and the facts of every progression
    total, entries = 0, 0
    for s, (groups, tables) in records.items():
        for q in (13, 17, 19):
            assert len(groups[q]) == q
            for t, grp in enumerate(groups[q]):
                for prog in grp:
                    a, cp, j, c, twoK, P, k = prog
                    f = prog[:5]
                    assert 0 < a and 0 < cp and cp % 2 == 1 and k < P and Q % P == 0
                    assert (9240 * P) % twoK == 0 and (9240 * P) % a == 0 and (9240 * P) % cp == 0
                    assert c == 2 ** j * cp and twoK == 2 ** ((j + 5) // 2)
                    assert cond(f, s + 9240 * k), (s, prog)
                    assert all(cond(f, s + 9240 * i) for i in range(k, Q, P)), (s, prog)
                    assert P % q == 0 and k % q == t, (s, q, t, prog)
                    total += 1
            entries += len(tables[q])
            assert tables[q] == sorted(set(tables[q])) and all(0 <= t < q for t in tables[q])
    assert total == 4182 and entries == 1187, (total, entries)
    # 2. the lifts: in a progression, or in the product of the tables
    covered, residual, product = 0, 0, 0
    rng = random.Random(38798760)
    sample = set()
    for s in c1.RESIDUAL:
        groups, tables = records[s]
        occ = {13: set(), 17: set(), 19: set()}
        for i in range(Q):
            if in_tables(tables, i):
                product += 1
            prog = covering(s, i, groups)
            if prog is not None:
                covered += 1
                if i < 40 or rng.random() < 0.02:
                    sample.add((s, i, prog))
            else:
                residual += 1
                assert in_tables(tables, i), (s, i)
                for q in (13, 17, 19):
                    occ[q].add(i % q)
        # the tables are exact projections of the residual lifts
        for q in (13, 17, 19):
            assert occ[q] == set(tables[q]), (q, s)
    assert covered == 112498 and residual == 38666 and product == 45115, (covered, residual, product)
    for s, i, prog in sample:
        r = s + 9240 * i
        for n in (r, r + M):
            w = c2.master(prog[0], prog[3], n)
            assert w is not None and c1.solves(n, w), (s, i, n)
    # 3. a full sweep over two periods on the hard class one mod twenty four
    fams2, residual2 = c2.read_lean()
    fams3, idx3, fams_for3 = c3.read_lean()
    done = skipped = 0
    for n in range(2, 2 * M):
        if n % 24 != 1:
            continue
        s = n % 9240
        if s in records and in_tables(records[s][1], n % M // 9240):
            skipped += 1
            continue
        w = c1.certificate(n)
        if w is None and n % c2.P not in residual2:
            w = c2.solve2(fams2, n)
        if w is None and not c3.residual(idx3, n % c3.M):
            w = c3.solve3(fams_for3, n)
        if w is None:
            prog = covering(s, n % M // 9240, records[s][0]) if s in records else None
            w = c2.master(prog[0], prog[3], n) if prog else None
        assert w is not None and c1.solves(n, w), n
        done += 1
    print(f"Stage4 certificate: {36 * Q} lifts of the 36 classes modulo {M}, "
          f"{covered} covered by {total} progressions, {residual} residual lifts inside the product of "
          f"three tables with {entries} entries ({product} lifts); {len(sample)} covered lifts verified at "
          f"both periods; {done} integers one mod twenty four below {2 * M} outside the tables all solved, "
          f"{skipped} inside the tables.")


if __name__ == "__main__":
    main()
