"""Independent certificate for Proofs/Stage4Data.lean and Proofs/Stage4.lean (exact arithmetic).

The Lean modules prove, by a kernel enumeration, that for M = 38798760 =
9240 * 13 * 17 * 19 every index i < 4199 of each of the thirty six residual
classes s modulo 9240 (the lift r = s + 9240 * i) either lies in a face
progression or has its residues modulo 13, 17 and 19 all in the allowed
tables of the base class, and conclude that every n at least two whose
residue modulo M is not residual (no record of its base class puts its index
in all three tables) is solvable. A progression (f, P, k) says that the
certificate of the family f = (a, cp, j) with c = 2^j*cp and
twoK = 2^((j+5)//2),

    (r + a) % twoK == 0,  (r + 4c) % a == 0,  (r * (r + a)) % cp == 0,

holds at every index i = k (mod P). A face progression has period 13, 17 or
19 and the records store it in the cell of its residue (at most one
progression per cell).

This script reads the records from the Lean source (so the two cannot drift)
and re-derives the facts without Lean:

1. the records: one per residual class modulo 9240; the facts of every stored
   progression: positive a and cp, odd cp, k < P, P | 4199, every modulus of
   the certificate divides 9240 * P, the certificate holds at s + 9240*k and
   along the whole progression, and the cell of the progression is its own;
   577 progressions and 1187 allowed residues;
2. every index is in a face or has all three residues allowed: 106049 and
   45115 indices; the tables are exact projections of the indices in no face;
   for face indices the full master witness (all three original conditions)
   solves the equation at r and r + M; the residual indices of the earlier
   search (those in no progression of any period, 38666 in number) all have
   all three residues allowed;
3. a full sweep: every integer n < 2M with n one mod twenty four whose index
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


def parse_bools(text):
    inner = text[1:-1].replace(" ", "")
    return [t == "true" for t in inner.split(",")] if inner else []


def parse_progs(text):
    """A literal of type List Prog4."""
    return [tuple(int(x) for x in m.groups()) for m in PROG.finditer(text)]


def split_groups(text):
    """The literals of the elements of a literal of a list of lists."""
    inner = text[1:-1]
    groups, pos = [], 0
    while True:
        j = inner.find("[", pos)
        if j < 0:
            return groups
        g = balanced(inner, j)
        groups.append(g)
        pos = j + len(g)


def parse_groups(text):
    """A literal of type List (List Prog4)."""
    return [parse_progs(g) for g in split_groups(text)]


def read_lean():
    """Parse the thirty six class records of the face / line / point layout."""
    text = open("Proofs/Stage4Data.lean", encoding="utf8").read()
    starts = [m.end() for m in re.finditer(r"^def class(\d+) : Class4 :=\n", text, re.M)]
    assert len(starts) == 36, len(starts)
    listed = re.search(r"^def data4 : List Class4 :=\n  \[(.*)\]$", text, re.M).group(1)
    assert listed.split(", ") == [f"class{k}" for k in range(36)]
    records = {}
    for start in starts:
        while text[start].isspace():
            start += 1
        body = balanced(text, start, "{", "}")
        s = int(re.match(r"\{ s := (\d+),", body).group(1))
        fields = {}
        for field in ("f13", "f17", "f19", "a13", "a17", "a19"):
            k = body.index(field + " :=") + len(field) + 3
            while body[k].isspace():
                k += 1
            fields[field] = balanced(body, k)
        rec = {
            "face": {13: parse_groups(fields["f13"]), 17: parse_groups(fields["f17"]), 19: parse_groups(fields["f19"])},
            "tables": {13: parse_bools(fields["a13"]), 17: parse_bools(fields["a17"]), 19: parse_bools(fields["a19"])},
        }
        assert s not in records
        records[s] = rec
    return records


def stored(rec):
    """Every progression stored in a record, with the period of its face."""
    out = []
    for q in (13, 17, 19):
        for cell in rec["face"][q]:
            out += [(q, p) for p in cell]
    return out


def status(s, i, rec):
    """The first alternative holding for index i of class s, in the order of the Lean enumeration."""
    for q in (19, 17, 13):
        for prog in rec["face"][q][i % q]:
            if i % prog[5] == prog[6]:
                return "face", prog
    if all(rec["tables"][q][i % q] for q in (13, 17, 19)):
        return "tables", None
    return None


def in_tables(rec, i):
    return all(rec["tables"][q][i % q] for q in (13, 17, 19))


def cond(f, r):
    a, cp, j, c, twoK = f
    return (r + a) % twoK == 0 and (r + 4 * c) % a == 0 and (r * (r + a)) % cp == 0


def main():
    records = read_lean()
    assert sorted(records) == sorted(c1.RESIDUAL)
    # 1. the records, the facts and the cells of every stored progression
    total, entries = 0, 0
    for s, rec in records.items():
        assert [len(rec["face"][q]) for q in (13, 17, 19)] == [13, 17, 19]
        assert [len(rec["tables"][q]) for q in (13, 17, 19)] == [13, 17, 19]
        entries += sum(sum(rec["tables"][q]) for q in (13, 17, 19))
        for q, prog in stored(rec):
            a, cp, j, c, twoK, P, k = prog
            f = prog[:5]
            assert 0 < a and 0 < cp and cp % 2 == 1 and k < P and Q % P == 0
            assert (9240 * P) % twoK == 0 and (9240 * P) % a == 0 and (9240 * P) % cp == 0
            assert c == 2 ** j * cp and twoK == 2 ** ((j + 5) // 2)
            assert cond(f, s + 9240 * k), (s, prog)
            assert all(cond(f, s + 9240 * i) for i in range(k, Q, P)), (s, prog)
            assert P == q and len(rec["face"][q][k]) == 1
            total += 1
    assert total == 577 and entries == 1187, (total, entries)
    # 2. the indices: a face, or all three residues allowed
    counts = {"face": 0, "tables": 0}
    rng = random.Random(38798760)
    sample = set()
    for s in c1.RESIDUAL:
        rec = records[s]
        noface = []
        for i in range(Q):
            st = status(s, i, rec)
            assert st is not None, (s, i)
            counts[st[0]] += 1
            if st[0] == "tables":
                noface.append(i)
            elif i < 40 or rng.random() < 0.02:
                sample.add((s, i, st[1]))
        # the tables are exact projections of the indices that lie in no face
        for q in (13, 17, 19):
            assert {i % q for i in noface} == {t for t in range(q) if rec["tables"][q][t]}, (q, s)
    assert counts == {"face": 106049, "tables": 45115}, counts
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
        if s in records and in_tables(records[s], n % M // 9240):
            skipped += 1
            continue
        w = c1.certificate(n)
        if w is None and n % c2.P not in residual2:
            w = c2.solve2(fams2, n)
        if w is None and not c3.residual(idx3, n % c3.M):
            w = c3.solve3(fams_for3, n)
        if w is None:
            prog = status(s, n % M // 9240, records[s])[1] if s in records else None
            w = c2.master(prog[0], prog[3], n) if prog else None
        assert w is not None and c1.solves(n, w), n
        done += 1
    print(f"Stage4 certificate: {36 * Q} indices of the 36 classes modulo {M}: {counts['face']} in a face, "
          f"{counts['tables']} with all three residues allowed (tables with {entries} entries); {total} stored face "
          f"progressions; {len(sample)} face indices verified at both periods; {done} integers one mod twenty four "
          f"below {2 * M} outside the tables all solved, {skipped} inside the tables.")


if __name__ == "__main__":
    main()
