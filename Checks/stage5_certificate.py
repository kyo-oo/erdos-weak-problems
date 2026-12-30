"""Independent certificate for Proofs/Faces.lean, Proofs/Stage5Data.lean and Proofs/Stage5.lean (exact arithmetic).

The Lean modules prove that every integer n at least two of a residual base
class is solvable unless the fourth stage leaves it undecided and the residue
of its index modulo 23 is allowed for its base class. A record of the prime 23
holds, for one base class s, the Boolean table a of the allowed residues
modulo 23 and, for every residue that is not allowed, a face progression
(a, cp, j, c, twoK, 23, rho) with cp odd, c = 2^j*cp, twoK = 2^((j+5)//2),
whose moduli divide 9240*23 and whose certificate

    (r + a) % twoK == 0,  (r + 4c) % a == 0,  (r * (r + a)) % cp == 0

holds at r = s + 9240*rho and therefore at every index congruent to rho
modulo 23.

This script reads the records from the Lean source (so the two cannot drift)
and re-derives the facts without Lean:

1. the records: one per residual class modulo 9240, tables of 23 entries;
   the facts of every stored face progression; a face exactly for the
   residues that are not allowed; 299 faces and 529 allowed residues;
2. the cover: for every base class, every index i of the fourth-stage tables
   and every t < 23, the index i5 = i + 4199*t with i5 % 23 not allowed is
   certified by the face of its residue at s + 9240*i5 (exact arithmetic);
3. witnesses: for random covered lifts the full master witness (all three
   original conditions) solves the equation at n = s + 9240*i5 and n + M5;
4. a sampled sweep: random integers n below 2*M5 with n one mod twenty four
   that are not undecided after the fifth stage are solved by the first- to
   fifth-stage families with an explicit witness.

Run: python3 -B Checks/stage5_certificate.py   (exits nonzero on any failure)
"""
import random
import re

import cover_certificate as c1
import stage2_certificate as c2
import stage3_certificate as c3
import stage4_certificate as c4

P = 23
Q4 = 4199
Q5 = Q4 * P
M4 = 38798760
M5 = 9240 * Q5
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


def read_lean():
    """Parse the thirty six records of Proofs/Stage5Data.lean: s, the table a, the cells f."""
    text = open("Proofs/Stage5Data.lean", encoding="utf8").read()
    starts = [m.end() for m in re.finditer(r"^def rec5_(\d+) : FaceRec :=\n", text, re.M)]
    assert len(starts) == 36, len(starts)
    listed = re.search(r"^def data5 : List FaceRec :=\n  \[(.*)\]$", text, re.M).group(1)
    assert listed.split(", ") == [f"rec5_{k}" for k in range(36)]
    records = {}
    for start in starts:
        while text[start].isspace():
            start += 1
        body = balanced(text, start, "{", "}")
        s = int(re.match(r"\{ s := (\d+),", body).group(1))
        fields = {}
        for field in ("a", "f"):
            k = body.index(field + " :=") + len(field) + 3
            while body[k].isspace():
                k += 1
            fields[field] = balanced(body, k)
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
    return records


def cond(f, r):
    a, cp, j, c, twoK = f
    return (r + a) % twoK == 0 and (r + 4 * c) % a == 0 and (r * (r + a)) % cp == 0


def main():
    records = read_lean()
    assert sorted(records) == sorted(c1.RESIDUAL)
    # 1. the records and the facts of every stored face
    faces = allowed = 0
    for s, (table, cells) in records.items():
        assert len(table) == 23 and len(cells) == 23
        allowed += sum(table)
        for rho, cell in enumerate(cells):
            if table[rho]:
                assert cell == [], (s, rho)
                continue
            assert len(cell) == 1, (s, rho)
            prog = cell[0]
            a, cp, j, c, twoK, P_, k = prog
            assert P_ == 23 and k == rho and 0 < a and 0 < cp and cp % 2 == 1
            assert (9240 * 23) % twoK == 0 and (9240 * 23) % a == 0 and (9240 * 23) % cp == 0
            assert c == 2 ** j * cp and twoK == 2 ** ((j + 5) // 2)
            assert cond(prog[:5], s + 9240 * rho), (s, prog)
            faces += 1
    assert faces == 299 and allowed == 529, (faces, allowed)
    # 2. the cover: every lift of the fourth-stage tables with a residue that is
    #    not allowed is certified by the face of its residue
    recs4 = c4.read_lean()
    rng = random.Random(892371480)
    covered = sample = 0
    for s in c1.RESIDUAL:
        table, cells = records[s]
        rec4 = recs4[s]
        for i in range(Q4):
            if not c4.in_tables(rec4, i):
                continue
            for t in range(P):
                i5 = i + Q4 * t
                rho = i5 % P
                if table[rho]:
                    continue
                prog = cells[rho][0]
                assert cond(prog[:5], s + 9240 * i5), (s, i, t)
                covered += 1
                if rng.random() < 0.001:
                    sample += 1
                    n = s + 9240 * i5
                    for m in (n, n + M5):
                        w = c2.master(prog[0], prog[3], m)
                        assert w is not None and c1.solves(m, w), (s, i5, m)
    # 3. a sampled sweep over two periods on the hard class one mod twenty four
    fams2, residual2 = c2.read_lean()
    fams3, idx3, fams_for3 = c3.read_lean()
    done = skipped = 0
    for _ in range(20000):
        n = 24 * rng.randrange(2 * M5 // 24) + 1
        s = n % 9240
        if s not in records or not c4.in_tables(recs4[s], n % M4 // 9240):
            undecided = False
        else:
            table, _ = records[s]
            undecided = table[(n % M5 // 9240) % P]
        if undecided:
            skipped += 1
            continue
        w = c1.certificate(n)
        if w is None and n % c2.P not in residual2:
            w = c2.solve2(fams2, n)
        if w is None and not c3.residual(idx3, n % c3.M):
            w = c3.solve3(fams_for3, n)
        if w is None:
            i5 = n % M5 // 9240
            table, cells = records[s]
            prog = c4.status(s, i5 % Q4, recs4[s])[1]
            if prog is None and not table[i5 % P]:
                prog = cells[i5 % P][0]
            w = c2.master(prog[0], prog[3], n) if prog else None
        assert w is not None and c1.solves(n, w), n
        done += 1
    print(f"Stage5 certificate: 36 classes, {faces} faces and {allowed} allowed residues modulo 23; "
          f"{covered} lifts of the fourth-stage tables with a residue that is not allowed all certified "
          f"({sample} verified by explicit witnesses at both periods); {done} sampled integers one mod "
          f"twenty four below {2 * M5} outside the fifth-stage tables all solved, {skipped} inside.")


if __name__ == "__main__":
    main()
