"""Literal integer formula, for inspection. The general bound is enormous.
No call to maximum is made on import. Do not attempt an exhaustive run
for n >= 2 on ordinary hardware.
"""
from itertools import combinations

def parameters(n):
    c = n*(n-1)//2
    d = 2*n+c
    m = 162*c
    r = 7**d
    j = (8*m+d)*(1+6*m)**(6*d+8)
    h = (r*(1+j))**r
    b = h+2
    s = 2+h*(b+1)**r
    q = 1+8*(8*s*m+d)*(b+1)**7
    return b,s,q

def grid(d,radius):
    # No materialization of the coordinate range.
    z = [-radius]*d
    while True:
        yield tuple(z)
        i = 0
        while i<d and z[i]==radius:
            z[i] = -radius
            i += 1
        if i==d:
            return
        z[i] += 1

def score(n, edges, z, s, q):
    val = sum(x**8 for x in z)
    for k,(i,j) in enumerate(combinations(range(n),2)):
        delta = (z[2*i]-z[2*j])**2+(z[2*i+1]-z[2*j+1])**2
        val += 8*s*q**2*(z[2*n+k]*delta-q**3)**2
        if (i,j) in edges:
            val += 8*s*q**4*(delta-q**2)**2
    return val

def maximum(n):
    if not isinstance(n,int) or n<0:
        raise ValueError("n must be a natural number")
    if n<2:
        return 0
    pairs = list(combinations(range(n),2))
    b,s,q = parameters(n)
    d = 2*n+len(pairs)
    for k in range(len(pairs),0,-1):
        for edges in combinations(pairs,k):
            for z in grid(d,b*q):
                if score(n,edges,z,s,q) <= (b+1)*q**8:
                    return k
    return 0
