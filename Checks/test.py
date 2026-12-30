from unit_formula import maximum,grid,score
from fractions import Fraction
from itertools import combinations
from random import Random
assert maximum(0)==maximum(1)==0
assert len(set(grid(4,2)))==5**4
rng=Random(137)
for n in range(2,7):
    pairs=list(combinations(range(n),2))
    for _ in range(100):
        s,q=rng.randrange(1,400),rng.randrange(1,30)
        z=tuple(rng.randrange(-50,51) for _ in range(2*n+len(pairs)))
        edges={ij for ij in pairs if rng.randrange(2)}
        x=[Fraction(k,q) for k in z]
        p=0
        for k,(i,j) in enumerate(pairs):
            d=sum((x[2*i+c]-x[2*j+c])**2 for c in range(2))
            p+=(x[2*n+k]*d-1)**2
            if (i,j) in edges:
                p+=(d-1)**2
        assert score(n,edges,z,s,q)==q**8*(8*s*p+sum(t**8 for t in x))
print("500 exact scaling checks and the grid iterator passed.")
# Cross-check the Wolfram prefix experiment independently.
for h in range(4,18):
    live=0
    for a in range(1,2**h+1):
        lo,up=2*a,2*a+1
        for n in range(1,h+1):
            a=(3*a+1)//2
            lo=a<<(n+1)
            up=min(3*up,lo+(1<<n))
            if up<=lo:
                break
        if up>lo:
            live+=1
    assert live==[8,12,18,27,40,60,90,134,201,302,452,678,1018,1527][h-4]
print("Mahler prefix counts agree at all 14 depths.")

def witness(n, i):
    x = n//4+1+i
    w, d = n*x, 4*x-n
    q = w
    divisors = [1]
    p = 2
    while p*p <= q:
        k = 0
        while q%p == 0:
            k += 1
            q //= p
        if k:
            divisors = [a*p**j for a in divisors for j in range(2*k+1)]
        p += 1
    if q>1:
        divisors = [a*q**j for a in divisors for j in range(3)]
    for a in divisors:
        b = w*w//a
        if (a+w)%d==0 and (b+w)%d==0:
            return x,(a+w)//d,(b+w)//d

assert all(witness(118801,i) is None for i in range(14))
x,y,z = witness(118801,14)
assert 4*x*y*z==118801*(x*y+y*z+z*x)
print("First successful offset for 118801 is 14.",x,y,z)

# The uniform cover of the hard class (Proofs/Cover.lean), second method.
import cover_certificate
cover_certificate.main()
import stage2_certificate
stage2_certificate.main()
import stage3_certificate
stage3_certificate.main()
import stage4_certificate
stage4_certificate.main()
import stage5_certificate
stage5_certificate.main()
import stages_certificate
stages_certificate.main()
