"""Independent certificate for the face stages Proofs/Stage6.lean, ..., Proofs/Stage25.lean (exact arithmetic).

Every stage k adds a prime p by the face cover of Proofs/Faces.lean. Its module
holds thirty six records (one per residual base class modulo 9240): the
Boolean table a of the allowed residues modulo p and, for every residue that
is not allowed, a face progression (a, cp, j, c, twoK, p, rho) with cp odd,
c = 2^j*cp, twoK = 2^((j+5)//2), whose moduli divide 9240*p and whose
certificate

    (r + a) % twoK == 0,  (r + 4c) % a == 0,  (r * (r + a)) % cp == 0

holds at r = s + 9240*rho, hence at every index congruent to rho modulo p
(the periodicity lemma of Proofs/Stage4.lean). An integer is undecided after
stage k when it is undecided after stage k - 1 and the residue of its index
modulo p is allowed.

This script reads the records of every stage from the Lean source and
re-derives the facts without Lean:

1. per stage: one record per base class, tables of p entries, the facts of
   every stored face progression, a face exactly for the residues that are
   not allowed, and the counts stated in the module;
2. per stage: the certificate of every stored face holds at random indices of
   its residue far beyond the first period (the transfer argument, checked
   concretely), and for random such indices the full master witness (all
   three original conditions) solves the equation at n = s + 9240*i and at
   n + M_k.

Run: python3 -B Checks/stages_certificate.py   (exits nonzero on any failure)
"""
import random
import re

import cover_certificate as c1
import stage2_certificate as c2
import stage4_certificate as c4
import stage5_certificate as c5
from math import prod

STAGES = [(6, 29), (7, 31), (8, 37), (9, 41), (10, 43), (11, 47), (12, 53), (13, 59), (14, 61), (15, 67),
           (16, 71), (17, 73), (18, 79), (19, 83), (20, 89), (21, 97), (22, 101), (23, 103), (24, 107), (25, 109)]
PROG = re.compile(r"\{ f := \{ a := (\d+), cp := (\d+), j := (\d+), c := (\d+), twoK := (\d+) \}, P := (\d+), k := (\d+) \}")


def balanced(text, start, open_c="[", close_c="]"):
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


def c4_tables(s):
    return c4.read_lean()[s]['tables'][13], c4.read_lean()[s]['tables'][17], c4.read_lean()[s]['tables'][19], c5.read_lean()[s][0]


def read_stage(k):
    """The records of Proofs/Stage<k>.lean: per base class the table and the cells."""
    text = open(f"Proofs/Stage{k}.lean", encoding="utf8").read()
    starts = [m.end() for m in re.finditer(rf"^def rec{k}_(\d+) : FaceRec :=\n", text, re.M)]
    assert len(starts) == 36, len(starts)
    listed = re.search(rf"^def data{k} : List FaceRec :=\n  \[(.*)\]$", text, re.M).group(1)
    assert listed.split(", ") == [f"rec{k}_{i}" for i in range(36)]
    records = {}
    for start in starts:
        while text[start].isspace():
            start += 1
        body = balanced(text, start, "{", "}")
        s = int(re.match(r"\{ s := (\d+),", body).group(1))
        fields = {}
        for field in ("a", "f"):
            j = body.index(field + " :=") + len(field) + 3
            while body[j].isspace():
                j += 1
            fields[field] = balanced(body, j)
        inner = fields["a"][1:-1].replace(" ", "")
        table = [t == "true" for t in inner.split(",")]
        cells, pos = [], 0
        inner = fields["f"][1:-1]
        while True:
            j = inner.find("[", pos)
            if j < 0:
                break
            cell = balanced(inner, j)
            cells.append([tuple(int(x) for x in m.groups()) for m in PROG.finditer(cell)])
            pos = j + len(cell)
        assert s not in records
        records[s] = (table, cells)
    q = int(re.search(rf"^def M{k} : Nat := 9240 \* (\d+)$", text, re.M).group(1))
    return records, q


def cond(f, r):
    a, cp, j, c, twoK = f
    return (r + a) % twoK == 0 and (r + 4 * c) % a == 0 and (r * (r + a)) % cp == 0


def main():
    rng = random.Random(670)
    Q = 96577
    allowed_per = {s: [sum(t) for t in c4_tables(s)] for s in c1.RESIDUAL}
    for k, p in STAGES:
        records, q = read_stage(k)
        assert q == Q * p, (k, q, Q * p)
        M = 9240 * q
        faces = allowed = 0
        for s, (table, cells) in records.items():
            assert len(table) == p and len(cells) == p
            allowed += sum(table)
            for rho, cell in enumerate(cells):
                if table[rho]:
                    assert cell == [], (k, s, rho)
                    continue
                assert len(cell) == 1, (k, s, rho)
                prog = cell[0]
                a, cp, j, c, twoK, P, kk = prog
                assert P == p and kk == rho and 0 < a and 0 < cp and cp % 2 == 1
                assert (9240 * p) % twoK == 0 and (9240 * p) % a == 0 and (9240 * p) % cp == 0
                assert c == 2 ** j * cp and twoK == 2 ** ((j + 5) // 2)
                assert cond(prog[:5], s + 9240 * rho), (k, s, prog)
                faces += 1
        # the transfer argument on random indices far beyond the first period,
        # and explicit witnesses for some of them
        checked = witnesses = 0
        for _ in range(3000):
            s = rng.choice(c1.RESIDUAL)
            table, cells = records[s]
            rho = rng.randrange(p)
            if table[rho]:
                continue
            prog = cells[rho][0]
            i = rho + p * rng.randrange(q // p)
            n = s + 9240 * i
            assert cond(prog[:5], n), (k, s, rho, i)
            checked += 1
            if witnesses < 40:
                for m in (n, n + M):
                    w = c2.master(prog[0], prog[3], m)
                    assert w is not None and c1.solves(m, w), (k, s, i, m)
                witnesses += 1
        print(f"Stage {k} certificate (prime {p}): 36 records, {faces} faces, {allowed} allowed residues; "
              f"{checked} random indices of faces certified, {witnesses} with explicit witnesses at both periods.")
        for s in c1.RESIDUAL:
            allowed_per[s].append(sum(records[s][0]))
        Q = q
    # the undecided share: by the Chinese remainder theorem the undecided indices of a
    # class are the product over the primes of its allowed residues (the tables of
    # stages 4 to k are tables of residues modulo coprime primes)
    und = sum(prod(xs) for xs in allowed_per.values())
    print(f"After stage {STAGES[-1][0]} (prime {STAGES[-1][1]}): {und} of {36 * Q} indices undecided, "
          f"{und / (36 * Q):.5f} of the integers one mod twenty four, {und / (36 * Q) / 24:.6f} of all integers.")


if __name__ == "__main__":
    main()
