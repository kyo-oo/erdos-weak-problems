"""Independent certificate for Proofs/Stage3.lean (second method, exact arithmetic).

The Lean module proves, through a kernel enumeration organized by base class,
that for M = 2042040 = 9240 * 13 * 17 every lift r = s + 9240*i (i < 221) of each
of the thirty six residual classes s modulo 9240 either carries a certificate
for one of a per-class list of families or has its index listed, and concludes
that every n at least two whose residue modulo M is not residual is solvable.
A family (a, cp, j, c, twoK) has c = 2^j * cp with cp odd and twoK = 2^K,
K = (j + 5) // 2; its certificate at r is

    (r + a) % twoK == 0,  (r + 4c) % a == 0,  (r * (r + a)) % cp == 0,

the hypotheses of the unified layer law at n = r. This script reads the
families, the per-class family lists and the index lists from the Lean source
(so the two cannot drift) and re-derives the facts without Lean:

1. the constant facts of every family, and the per-class lists are subsets;
2. every lift is covered by a family of its base class or listed, never both;
   the listed indices are 3324 in total, and for every covered lift the full
   master witness (all three original conditions) solves the equation at both
   lifts r and r + M of the period;
3. every integer n < M with n one mod twenty four and n outside the listed
   classes is solved by the first-, second- or third-stage families.

Run: python3 -B Checks/stage3_certificate.py   (exits nonzero on any failure)
"""
import re

import cover_certificate as c1
import stage2_certificate as c2

M = 2042040
Q = 221
ENTRY = re.compile(r"\{ a := (\d+), cp := (\d+), j := (\d+), c := (\d+), twoK := (\d+) \}")


def section(text, name):
    start = text.index(name)
    return text[start:text.index("| _ => []", start)]


def parse_cases(text):
    out = {}
    for m in re.finditer(r"\| (\d+) =>\n(.*?)(?=\n  \| \d+ =>|\Z)", text, re.S):
        out[int(m.group(1))] = m.group(2)
    return out


def read_lean():
    text = open("Proofs/Stage3.lean", encoding="utf8").read()
    fams = [tuple(int(x) for x in e) for e in ENTRY.findall(section(text, "def fams3"))]
    idx = {s: [int(t) for t in re.findall(r"\d+", body)] for s, body in parse_cases(section(text, "def idx3")).items()}
    fams_for = {s: [tuple(int(x) for x in e) for e in ENTRY.findall(body)]
                for s, body in parse_cases(section(text, "def famsFor3")).items()}
    return fams, idx, fams_for


def cond(f, r):
    a, cp, j, c, twoK = f
    return (r + a) % twoK == 0 and (r + 4 * c) % a == 0 and (r * (r + a)) % cp == 0


def solve3(fams_for, n):
    r = n % M
    s = r % 9240
    for f in fams_for.get(s, []):
        if cond(f, r):
            w = c2.master(f[0], f[3], n)
            if w is not None:
                return w
    return None


def residual(idx, r):
    return r // 9240 in idx.get(r % 9240, [])


def main():
    fams, idx, fams_for = read_lean()
    # 1. the constant facts and the subsets
    for a, cp, j, c, twoK in fams:
        assert cp % 2 == 1 and M % (4 * a) == 0 and M % cp == 0 and twoK == 2 ** ((j + 5) // 2)
        assert M % twoK == 0 and c == 2 ** j * cp and j + 4 <= 2 * ((j + 5) // 2)
    assert len(fams) == len(set(fams)) == 64
    for s, fl in fams_for.items():
        assert all(f in fams for f in fl), s
    assert sum(len(v) for v in idx.values()) == 3324
    assert all(v == sorted(set(v)) and max(v) < Q for v in idx.values())
    # 2. the lifts
    covered = 0
    for s in c1.RESIDUAL:
        for i in range(Q):
            r = s + 9240 * i
            hit = next((f for f in fams_for[s] if cond(f, r)), None)
            if hit is not None:
                covered += 1
                assert not residual(idx, r), r
                w = c2.master(hit[0], hit[3], r)
                assert w is not None and c1.solves(r, w), r
                wn = c2.master(hit[0], hit[3], r + M)
                assert wn is not None and c1.solves(r + M, wn), r
            else:
                assert residual(idx, r), r
                assert all(not cond(f, r) for f in fams), r
    assert covered == 4632
    # 3. a finite sweep over one period on the hard class
    fams2, residual2 = c2.read_lean()
    checked = 0
    for n in range(2, M):
        if n % 24 != 1 or residual(idx, n % M):
            continue
        w = c1.certificate(n)
        if w is None and n % c2.P not in residual2:
            w = c2.solve2(fams2, n)
        if w is None:
            w = solve3(fams_for, n)
        assert w is not None and c1.solves(n, w), n
        checked += 1
    print(f"Stage3 certificate: {36 * Q} lifts of the 36 classes modulo {M}, "
          f"{covered} covered by {len(fams)} families, "
          f"{sum(len(v) for v in idx.values())} residual classes; "
          f"{checked} integers one mod twenty four below {M} outside the classes all solved.")


if __name__ == "__main__":
    main()
