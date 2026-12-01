"""Exact full coefficient of a sparse ordinary plus sparse reflected polynomial.
Interval DP, including deliberately relaxed (not certifying realizability) states.
"""
from functools import lru_cache
from spectra import check,pm,zeta,bits
NEG=float('-inf');POS=float('inf');ALL=(NEG,POS)

def top(table,a,b):
    table=tuple(table)
    @lru_cache(None)
    def info(f):
        u=zeta(f);v=zeta(f[::-1]);return sum(map(bool,u)),sum(map(bool,v)),u[-1]
    @lru_cache(None)
    def solve(f,a,b):
        if a==0 or b==0:
            u,v,full=info(f)
            if a==0:return (0,0) if v<=b else None
            return (full,full) if u<=a else None
        if len(f)==1:return ALL
        m=len(f)//2;f0=f[:m];f1=f[m:];D=tuple(x-y for x,y in zip(f1,f0));out=None
        for i in range(a+1):
            for j in range(b+1):
                z=solve(D,i,j)
                if z is None:continue
                v=solve(f0,a-i,b);w=solve(f1,a,b-j)
                if v is None or w is None:continue
                lo=NEG if w[0]==NEG or v[1]==POS else w[0]-v[1]
                hi=POS if w[1]==POS or v[0]==NEG else w[1]-v[0]
                l=max(z[0],lo);h=min(z[1],hi)
                if l<=h:out=(l,h) if out is None else (min(out[0],l),max(out[1],h))
                if out==ALL:return out
        return out
    try:return solve(table,a,b)
    finally:solve.cache_clear();info.cache_clear()

def cutoff(b):return (4*b*(b+1)).bit_length()
def weight(table,T,b):
    vs=list(bits(T));f=tuple(-table[sum(vs[v.bit_length()-1] for v in bits(s))] for s in range(1<<len(vs)))
    I=top(f,b,b+1);check(I is not None and I[0]==I[1],'sparse DP not identified');return I[0]
