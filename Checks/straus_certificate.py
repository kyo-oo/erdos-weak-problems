"""E-S CERTIFICATE — every prime p === 1 mod 24, p <= 10^6, gets a verified row.
Fast path: (d, T-type) classification; full Fraction verification of every witness.
"""
import sys, time
from fractions import Fraction
from sympy import factorint, primerange

DMAX = 499

def divs(n):
    f = factorint(n)
    out = [1]
    for p, e in f.items():
        out = [t * p**k for t in out for k in range(e+1)]
    return out

def witness(p, d):
    if (p + d) % 4 or d > 2*p:
        return None
    x = (p + d) // 4
    w = p * x
    if x <= 0 or w <= 0:
        return None
    # T4: r = x
    r = x
    if r <= w and w*w % r == 0:
        s = w*w // r
        if (r + w) % d == 0 and (s + w) % d == 0:
            return ('T4', d, x, (r+w)//d, (s+w)//d)
    # T3: r = 2^j x
    t = 2
    while t <= x and x % t == 0:
        r = t * x
        if r <= w and w*w % r == 0:
            s = w*w // r
            if (r + w) % d == 0 and (s + w) % d == 0:
                return ('T3', d, x, (r+w)//d, (s+w)//d)
        t *= 2
    # T1/T2: r = e or e*p, e | x^2, e <= x (T2) or e <= w (T1)
    for e in divs(x*x):
        if e <= w:
            r = e
            if r % d == (-w) % d:
                s = w*w // r
                if (s + w) % d == 0:
                    return ('T1', d, x, (r+w)//d, (s+w)//d)
        if e <= x:
            r = e * p
            if r <= w and r % d == (-w) % d:
                s = w*w // r
                if (s + w) % d == 0:
                    return ('T2', d, x, (r+w)//d, (s+w)//d)
    return None

def main():
    hi = int(sys.argv[1]) if len(sys.argv) > 1 else 1000000
    t0 = time.time()
    primes = [p for p in primerange(2, hi+1) if p % 24 == 1 and p >= 73]
    bad = []
    tally = {}
    for p in primes:
        got = None
        for d in range(3, DMAX+1, 4):
            got = witness(p, d)
            if got:
                break
        if not got:
            for d in range(503, 2*p, 4):
                got = witness(p, d)
                if got:
                    break
        if not got:
            bad.append(p)
            continue
        typ, d, x, y, z = got
        assert Fraction(1,x) + Fraction(1,y) + Fraction(1,z) == Fraction(4,p), f"FRACTION FAIL p={p}"
        tally[typ] = tally.get(typ, 0) + 1
    print(f"primes p === 1 mod 24 in [73, {hi}]: {len(primes)}")
    print(f"witnesses found: {len(primes)-len(bad)}, FAILED: {bad}")
    print(f"type tally: {tally}")
    print(f"ALL p === 1 mod 24 <= {hi}: certified ({time.time()-t0:.1f}s)" if not bad else "CERTIFICATE FAILED")

if __name__ == "__main__":
    main()
