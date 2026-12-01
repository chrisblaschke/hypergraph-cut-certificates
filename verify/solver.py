"""CUT-only positive-scale solver. All masks refer to current representatives."""
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations
from math import ceil
import networkx as nx
import z3
from spectra import bits,subs,cut,check,pm,val,learn_positive
from demix import weight,cutoff

def lp(types,eq,rhs,cap=None,backend='z3'):
    ts=list(types)
    if backend=='ellipsoid':
        from bitlp import solve as bit_solve
        a=list(map(list,eq));y=list(rhs);n=len(ts)
        if cap is not None:a=[v+[0] for v in a]+[[1]*(n+1)];y.append(cap);n+=1
        x=bit_solve(a,y,n);check(x is not None,'infeasible bit LP');return {e:v for e,v in zip(ts,x) if v}
    check(backend=='z3','unknown LP backend');w=[z3.Real('w%d'%i) for i in range(len(ts))];s=z3.SolverFor('QF_LRA');s.add(*[v>=0 for v in w]);
    if cap is not None:s.add(z3.Sum(w)<=cap)
    for row,y in zip(eq,rhs):s.add(z3.Sum([z3.RealVal(str(c))*v for c,v in zip(row,w) if c])==z3.RealVal(str(y)))
    check(s.check()==z3.sat,'infeasible LP');m=s.model();out={}
    for t,v in zip(ts,w):
        x=m.eval(v,model_completion=True).as_fraction()
        if x:out[t]=x
    return out

def fit(P,U,r,backend):
    even={t:-v for t,v in P.items() if t and v};check(all(t.bit_count()%2==0 and v>0 for t,v in even.items()),'even spectrum');cand=set(even)
    for t in even:
        if t.bit_count()>=r:continue
        for b in bits(U^t):
            e=t|b
            if all(e^a in even for a in bits(e)):cand.add(e)
    ts=sorted(cand);rows=sorted(even)
    # A proper odd candidate has every even coatom, so every even subface is legal.
    X=lp(ts,([int(t&~e==0) for e in ts] for t in rows),[even[t] for t in rows],backend=backend);return Counter({e:v*(1<<(e.bit_count()-1)) for e,v in X.items()})

def reduce_support(R):
    # Eliminate null directions until support size is at most the number of rows.
    es=list(R);rows=sorted({t for e in es for t in subs(e) if t and t.bit_count()%2==0});x={e:Q(R[e])/(1<<(e.bit_count()-1)) for e in es}
    while len(x)>len(rows):
        es=list(x);piv={};dep=None
        for j,e in enumerate(es):
            c=[Q(not (s&~e)) for s in rows];u=[Q(i==j) for i in range(len(es))]
            for i in sorted(piv):
                if (w:=c[i]):
                    a,b=piv[i];c=[v-w*y for v,y in zip(c,a)];u=[v-w*y for v,y in zip(u,b)]
            i=next((i for i,w in enumerate(c) if w),None)
            if i is None:dep=u;break
            w=c[i];piv[i]=([v/w for v in c],[v/w for v in u])
        check(dep is not None,'rank');step=min(x[e]/w for e,w in zip(es,dep) if w>0);x={e:y for e,w in zip(es,dep) if (y:=x[e]-step*w)}
    return Counter({e:v*(1<<(e.bit_count()-1)) for e,v in x.items()})

def graph(U,E):
    G=nx.DiGraph();G.add_nodes_from(bits(U));inf=1+sum(E.values())
    for i,(e,w) in enumerate(E.items(),1):
        a,b=-2*i,-2*i+1;G.add_edge(a,b,capacity=w)
        for v in bits(e):G.add_edge(v,a,capacity=inf);G.add_edge(b,v,capacity=inf)
    return G

def safe(U,E,c):
    if not E:return None
    G=graph(U,E)
    for x,y in combinations(bits(U),2):
        if nx.minimum_cut_value(G,x,y,flow_func=nx.algorithms.flow.edmonds_karp)>=c:return x,y
    return None

def project(E,x,y):
    J=Counter()
    for e,w in E.items():
        if y&e:e=(e^y)|x
        if e.bit_count()>1:J[e]+=w
    return J

def nbs(M,v):return sum((e^v) for e in M if e&v)
def native(s,vs):return sum(vs[b.bit_length()-1] for b in bits(s))

def witness(F,vs,b,q,st):
    def prefix(t,extract=False):
        d=min(t,q);cap=1+b*(1<<(q if extract else q-1));S=learn_positive(t,d,lambda s:b-F(native(s,vs)),cap)
        if extract:
            check(S is not None,'first rank jump');return native(next(a for a in S if a.bit_count()==q),vs)
        return S is None or any(a.bit_count()>=q for a in S)
    if len(vs)<q or not prefix(len(vs)):return 0
    l=q-1;h=len(vs)
    while l+1<h:
        m=(l+h)//2
        if prefix(m):h=m
        else:l=m
    st['witness']+=1;return prefix(h,True)

def peel(F,U,b,q,n,st):
    lim=b*(q-1)+1;L=0
    def scan(z):
        nonlocal L
        if not z or L.bit_count()>=lim or not F(z):return
        if z&(z-1)==0:L|=z;return
        a=sum(list(bits(z))[:z.bit_count()//2]);scan(a);scan(z^a)
    for j in range((n-1).bit_length()):
        a=sum(v for v in bits(U) if ((v.bit_length()-1)>>j)&1);scan(a&~L);scan((U^a)&~L)
    T=witness(F,list(bits(L)),b,q,st)
    if not T:return 0,0
    @lru_cache(None)
    def mass(Z):
        extras=Z^T;groups=list(bits(T))+([extras] if extras else [])+([U^Z] if U!=Z else []);full=(1<<q)-1
        tab=[F(native(s,groups)) for s in range(1<<len(groups))];st['interval_tables']+=1
        return weight(tab,full,b)+(weight(tab,full|(1<<q),b) if extras else 0)
    z=U
    def trim(g):
        nonlocal z
        if not g:return
        if mass(z^g)>0:z^=g;return
        if g&(g-1):
            a=sum(list(bits(g))[:g.bit_count()//2]);trim(a);trim(g^a)
    trim(U^T);return z,mass(z)

def solve(n,k,oracle,st=None,audit=None,backend='ellipsoid',*,metadata=None):
    """Optionally record the final block count m and the residual rank bound r."""
    st=Counter() if st is None else st;check(n>=1 and k>=1,'domain');B=ceil(2*k);q=cutoff(B);q+=q%2;r=q+1;D=r*(r-1)//2;C=2*D*ceil(k)
    U=(1<<n)-1;blocks={v:v for v in bits(U)};P=Counter();M=Counter();G=Counter();J=Counter();todo=None;old=0;cost=0
    scan=True
    cache=lru_cache(None)(oracle)
    def h(s):return cache(sum(blocks[v] for v in bits(s)))-cut(P,s)
    def merge(x,y):
        nonlocal P,M,G,U,todo,old,scan
        scan=True
        if todo is not None:
            st['phase II merge']+=1
            common=nbs(M,x)&nbs(M,y);todo={(((e^y)|x) if e&y else e) for e in todo if e!=x|y};todo.update(x|v for v in bits(common))
        J[x|y]+=k;blocks[x]|=blocks.pop(y);U^=y;old&=~(x|y);P=project(P,x,y);M=project(M,x,y);G=project(G,x,y)
    while True:
        if scan:
            scan=False
            ab=safe(U,G,C)
            if ab:merge(*ab);st['surrogate merge']+=1;continue
        if todo is None and U&~old==0:todo=set(M)
        if todo is not None:
            if not todo:break
            e=min(todo);todo.remove(e);x=e&-e;y=e^x
        else:
            x=(U&~old)&-(U&~old);W=U&~(x|nbs(M,x));hit=lambda s:h(x)+h(s)-h(x|s)>0
            if not hit(W):old|=x;continue
            while W&(W-1):
                a=sum(list(bits(W))[:W.bit_count()//2]);W=a if hit(a) else W^a
            y=W;e=x|y
        t=h(x)+h(y)-h(e)
        if t>=2*k:merge(x,y);st['anchor merge']+=1;continue
        # b bounds mass for the nonnegative spectral shift; ceil(t) is fine for that shift.
        F=lru_cache(None)(lambda z:t-(h(z|x)+h(z|y)-h(z)-h(z|e)))
        # witness()'s additive shift is b; replace F by itself only with an integral upper bound.
        # Use the global ceiling for mass and support when t is fractional.
        b=max(1,ceil(t));localq=cutoff(b);localq+=localq%2
        tail,w=peel(F,U^e,b,localq,n,st) if t else (0,0)
        if tail:
            edge=e|tail;check(w>=1,'physical floor');P[edge]+=w;G[edge]+=D;cost+=edge.bit_count()-1;st['peel']+=1;scan=True
            if todo is not None:
                st['phase II peel']+=1
                st['phase II peel',e]+=1
                todo.add(e)
        elif todo is None:M[e]+=1;G[e]+=1;cost+=1;st['mark']+=1;scan=True
    check(cost<=C*(n-1),'potential');H=Counter();T=U
    while T:
        v=min(bits(T),key=lambda x:(nbs(M,x)&T).bit_count());W=nbs(M,v)&T;vs=list(bits(W));T^=v
        def pv(s):x=native(s,vs);return h(x|v)-h(x)
        S=learn_positive(len(vs),r-1,pv,1+B*len(vs)*(1<<(r-1)));check(S is not None,'marginal');st['marginals']+=1
        for t,y in S.items():
            e=native(t,vs);H[e]+=y/2;H[e|v]-=y/2
    if audit:audit(blocks,P,H)
    res=fit(H,U,r,backend);peeled=P.copy();P.update(res);todo=None
    while (ab:=safe(U,P,k)):
        res=project(res,*ab);peeled=project(peeled,*ab);merge(*ab);st['final merge']+=1
    if metadata is not None:metadata.update(m=len(blocks),r=r)
    st['queries']+=cache.cache_info().misses;peeled.update(reduce_support(res));peeled.update(J);return peeled
