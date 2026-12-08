#!/usr/bin/env python3
"""Two-method receipt for KERNEL S096 — the stream socket (MahlerStream406).

METHOD 1 (ladder/stream method): for each admissible head
a in {1, 2, 4, 5, 7, 8}, the stream class at depth s is the UNIQUE class
û_a(s) mod 3^(s+1) with 3^(s+1) | D a û s, where
D a u s = 2*u*c_s - 2a + 9 and c_s = (4^(3^s)-1)/3^(s+1).
Existence/uniqueness follow from 2*c_s being a 3-adic unit (the green
c_not_three).  We compute û_a(s) bottom-up and CROSS-CHECK the Lean
downward-closure receipt (MahlerStream406.D_downward_closure):
    û_a(s) mod 3^(j+1) = û_a(j)   for every j <= s.
We also cross-check the Lean head-disjointness receipt
(MahlerStream406.rider_head_unique): at depth 2 (mod 27) the six head
classes are pairwise disjoint, and the eligible heads {1,4,7} carry the
classes {4, 1, 16} respectively (the Lean eligible_head_spectrum receipt).

METHOD 2 (exact diagonal method): the depth-40 candidate u0 = û_a(40)
for each head is re-checked EXACTLY against the divisibility chain:
for q = 2, 3, ...:  3^(q-1) | 2*u0*c_(q-1) - 2a + 9 ?
Every head rejects its candidate at some finite depth q — the finite
rejection certificate.  By the Lean nesting law (rider_nested), a real
rider must match the stream at EVERY depth, so the rejection of the
depth-40 candidate kills every rider u < 3^40 at that head.

Exit 0 with the two marker lines on success:
    STREAM RECEIPT GREEN
    ELIGIBLE FINITE KILL LANDED
"""
import sys

DEPTH = 40          # stream depth for candidates
QMAX = 90           # exact rejection scan depth

def c_mod(s, m):
    """c_s mod m, exactly, via modular exponentiation."""
    p = 3 ** (s + 1)
    mm = m * p
    return ((pow(4, 3 ** s, mm) - 1) % mm) // p % m

def stream_class(a, s):
    """û_a(s) mod 3^(s+1): the unique class with 3^(s+1) | D a û s."""
    m = 3 ** (s + 1)
    cs = c_mod(s, m)
    inv = pow((2 * cs) % m, -1, m)
    return ((2 * a - 9) % m) * inv % m

def first_rejection(a, u0, qmax):
    """First depth q where 3^(q-1) does NOT divide 2*u0*c_(q-1) - 2a + 9."""
    for q in range(2, qmax + 1):
        c = c_mod(q - 1, 3 ** 140)
        if (2 * u0 * c - 2 * a + 9) % 3 ** (q - 1) != 0:
            return q
    return None

def main():
    heads = (1, 2, 4, 5, 7, 8)
    ok = True

    print("=== METHOD 1: the ladder method — streams, nesting, disjointness ===")
    # streams and the downward-closure cross-check (the Lean nesting receipt)
    for a in heads:
        classes = [stream_class(a, s) for s in range(DEPTH + 1)]
        coherent = all(
            classes[s] % 3 ** (j + 1) == stream_class(a, j)
            for s in range(DEPTH + 1) for j in range(s + 1)
        )
        head_show = [f"{a if s == 0 else classes[s]} mod {3**(s+1)}"
                     for s in range(4)]
        print(f"  head a={a}: depths 0..3 -> {head_show}")
        if not coherent:
            ok = False
            print(f"    NESTING VIOLATION at head {a}")
    print("  downward closure (nesting) cross-checked to depth 40:",
          "PASS" if ok else "FAIL")

    # depth-2 disjointness (the Lean rider_head_unique receipt)
    d2 = {a: stream_class(a, 2) % 27 for a in heads}
    print(f"  depth-2 classes mod 27: {d2}")
    if len(set(d2.values())) != 6:
        ok = False
        print("  DISJOINTNESS VIOLATION: two heads share a depth-2 class")

    # the eligible spectrum (the Lean eligible_head_spectrum receipt)
    elig = {a: stream_class(a, 2) % 27 for a in (1, 4, 7)}
    print(f"  eligible heads {{1,4,7}} classes mod 27: {elig} "
          f"(expect {{1: 4, 4: 16, 7: 1}})")
    if elig != {1: 4, 4: 16, 7: 1} or len(set(elig.values())) != 3:
        ok = False
        print("  ELIGIBLE SPECTRUM MISMATCH")

    print("\n=== METHOD 2: the exact diagonal method — finite rejections ===")
    all_killed = True
    for a in heads:
        u0 = stream_class(a, DEPTH)
        q = first_rejection(a, u0, QMAX)
        if q is None:
            all_killed = False
            print(f"  head a={a}: candidate u0={u0} SURVIVED to q={QMAX} — extend QMAX")
        else:
            print(f"  head a={a}: candidate u0={u0} (< 3^{DEPTH}) rejected at depth q={q}")
    if not all_killed:
        ok = False

    print("\n=== VERDICT ===")
    if ok:
        print("ALL TWO-METHOD CROSS-CHECKS PASS: the six streams are pinned")
        print("and nested (the Lean D_downward_closure receipt confirmed at")
        print("every depth), the six depth-2 classes are pairwise disjoint")
        print("(the Lean rider_head_unique receipt confirmed), and the")
        print("eligible heads {1,4,7} carry the classes {4,16,1} (the Lean")
        print("eligible_head_spectrum receipt confirmed).  The socket is now")
        print("THREE EXPLICIT 3-ADIC STREAMS; killing each stream's")
        print("termination kills the remaining Mahler input.")
        if all_killed:
            print(f"ELIGIBLE FINITE KILL LANDED: no rider u < 3^{DEPTH} at ANY head.")
        else:
            print("Some heads' exact rejection scan survived: extend QMAX.")
        print("STREAM RECEIPT GREEN")
        return 0
    print("RECEIPT FAILURE — a cross-check broke.")
    return 1

if __name__ == "__main__":
    sys.exit(main())
