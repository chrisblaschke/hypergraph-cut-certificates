"""Exact all-cut observer; no Python asserts. Run under -O."""
from solver import *
from spectra import code, mixed_weight, cutoff as mixed_cutoff
from demix import top,weight
from itertools import product
from random import Random
from math import comb,log,sqrt
rng=Random(41092)

def radial_lp():
    # True weights: one full edge and 1 unit at rank 2, averaged over all pairs
    # would not be integral. Use just 2 copies of the full edge instead.
    b=2;q=ceil(2*log(3*sqrt(6)*b)/log(5/4));js=list(range(2,q+1));rows=range(1,q//2+1)
    H=lp(js,([1-Q(comb(i,j)+comb(q-i,j),comb(q,j)) for j in js] for i in rows),[b]*len(rows),b)
    check(abs(H.get(q,0)-b)<Q(1,2),'LP quantitative rounding');print('actual symmetry-reduced LP at q1 =',q,flush=True)
    # No symmetry imposed in these projected LPs. Check all equations exactly.
    for m in range(3,7):
        U=(1<<m)-1;H={U:2,3:1};es=[e for e in subs(U) if e.bit_count()>1];J=lp(es,([int(bool(e&s and e&~s)) for e in es] for s in range(1,1<<(m-1))),[cut(H,s) for s in range(1,1<<(m-1))],3)
        check(all(cut(J,s)==cut(H,s) for s in subs(U)),'bin LP')

def unit():
    for d,r in ((5,2),(8,3),(16,2),(21,3)):
        c=code(d,r)
        for j in range(r+1):
            for ix in combinations(range(d),j):
                e=sum(1<<i for i in ix);u=sum(((e&t).bit_count()%2)<<j for j,t in enumerate(c.rows));check(c.decode(u)==e,'BCH')
    # Strictly compressed case: 41 variables, 5 atoms; not a Boolean-cube table.
    d=41;P={0:Q(5,3),1:2,1<<39:13,(1<<40)|32:Q(7,4),15<<13:Q(4,3)};seen=set()
    def f(s):seen.add(s);return val(P,s)
    check(learn_positive(d,4,f)==P,'sparse dictionary');print('41-variable positive interpolation, unique evaluations',len(seen),flush=True)
    ncase=0
    for b in range(1,9):
        q,_=mixed_cutoff(b);m=q+2;U=(1<<m)-1
        for i in range(4):
            E=U if i==0 else U^1^4;H=Counter({E:Q(11,7)});
            for _ in range(b-1):
                e=rng.randint(1,U)
                if e.bit_count()>1:H[e]+=Q(rng.randint(2,7),2)
            tab=[cut(H,s) for s in range(U+1)];check(mixed_weight(tab,E,b)==H[E],'true rational mixed weight');X=U^2;check(mixed_weight(tab,X,b)==H[X],'also absent/other target');ncase+=1
    print('exact mixed tables including odd ranks and outside bins',ncase,flush=True)

def one(n,k,H,st):
    U=(1<<n)-1
    def audit(blocks,P,W):
        B=sum(blocks);true=Counter()
        for e,w in H.items():
            t=sum(v for v,x in blocks.items() if x&e)
            if t.bit_count()>1:true[t]+=w
        check(all(w<=true[e] for e,w in P.items()),'physical mass');check(all(val(W,s)==cut(true,s)-cut(P,s) for s in subs(B)),'all learned residual cuts')
    J=solve(n,k,lambda s:cut(H,s),st,audit,backend='z3');check(all(w>0 for w in J.values()),'nonnegative certificate');check(all(min(k,cut(H,s))==min(k,cut(J,s)) for s in subs(U)),'all truncated cuts');check(sum(w*e.bit_count() for e,w in J.items())<=2*k*(n-1),'weighted incidence')

def end():
    st=Counter();cases=0
    for n in (1,2,3,4):
        E=[t for t in range(1<<n) if t.bit_count()>1]
        masks=range(1<<len(E)) if n<=3 else [rng.randrange(1<<len(E)) for _ in range(96)]
        for m in masks:
            one(n,Q(rng.randint(2,9),2),Counter({e:Q(3+i%4,3) for i,e in enumerate(E) if m>>i&1}),st);cases+=1
    for n in range(5,9):
        for i in range(12):
            H=Counter();U=(1<<n)-1
            for j in range(rng.randrange(1,10)):
                t=rng.randrange(1,U+1)
                if t.bit_count()>1:H[t]+=Q(rng.randrange(4,12),4)
            one(n,rng.randint(1,5),H,st);cases+=1
    for n,w,k in ((8,1,2),(9,Q(17,13),2),(9,Q(9,7),4)):
        U=(1<<n)-1;one(n,k,Counter({U:w,3:1}),st);cases+=1
    check(st['interval_tables'] and st['peel'] and st['final merge'] and st['anchor merge'],'branches');print('end-to-end cases',cases,'counts',dict(st),flush=True)
def intervals():
    cases=0
    for tab in product((-1,0,1),repeat=4):
        vals={(a,b):top(tab,a,b) for a in range(4) for b in range(4)}
        for (a,b),u in vals.items():
            for (c,d),v in vals.items():
                if u is not None and v is not None and (a+c)*(b+d)<4:check(u[0]==u[1]==v[0]==v[1],'relaxed cross-budget theorem')
        cases+=1
    for b in (1,2,3,4,5):
        q=cutoff(b);U=(1<<q)-1
        for i in range(8):
            def gen():return {e:rng.choice((-3,-1,2,5))*Q(1,7) for e in rng.sample(range(U+1),b)}
            A=gen();B=gen();A[U]=A.pop(next(iter(A)));tab=[sum(w for e,w in A.items() if not e&~s)+sum(w for e,w in B.items() if not e&s) for s in range(U+1)];check(top(tab,b,b)==(A[U],A[U]),'signed planted top');cases+=1
    print('interval DP transcript / signed decomposition cases',cases,flush=True)
if __name__=='__main__':radial_lp();unit();intervals();end();print('PASS',flush=True)
