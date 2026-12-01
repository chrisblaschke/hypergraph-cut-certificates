"""Exact positive Walsh interpolation, BCH syndromes, and mixed-basis decoder."""
from fractions import Fraction as Q
from itertools import combinations
from functools import lru_cache

def check(ok,msg):
    if not ok: raise RuntimeError(msg)
def bits(z):
    while z:
        b=z&-z;yield b;z-=b
def subs(z):
    t=z
    while True:
        yield t
        if not t:break
        t=(t-1)&z
def pm(z):return -1 if z.bit_count()%2 else 1
def cut(H,s):return sum(w for e,w in H.items() if e&s and e&~s)
def val(P,s):return sum(pm(t&s)*w for t,w in P.items())
def zeta(P):
    a=list(P);n=len(a).bit_length()-1
    for j in range(n):
        b=1<<j
        for s in range(len(a)):
            if s&b:a[s]-=a[s^b]
    return a

def rem(x,p):
    while x.bit_length()>=p.bit_length():x^=p<<(x.bit_length()-p.bit_length())
    return x
@lru_cache(None)
def modulus(b):
    for p in range((1<<b)|1,2<<b,2):
        if all(rem(p,g) for j in range(1,b//2+1) for g in range(1<<j,2<<j)):return p
    raise RuntimeError('no field')
class Code:
    def __init__(self,d,r):
        self.d=d;self.r=min(d,r);self.b=max(1,(max(1,d)-1).bit_length());self.p=modulus(self.b);self.mask=(1<<self.b)-1
        self.h=2*self.r*self.b;self.columns=[]
        for i in range(d):
            x=1;t=0
            for j in range(2*self.r):t|=x<<(self.b*j);x=self.mul(x,i)
            self.columns.append(t)
        # Eliminate dependent rows while retaining a way to expand syndromes.
        piv={};self.rows=[];self.rebuild=[]
        for j in range(self.h):
            row=sum(1<<i for i,c in enumerate(self.columns) if c>>j&1);v=row;expr=0
            while v and v.bit_length() in piv:
                w,t=piv[v.bit_length()];v^=w;expr^=t
            if v:
                t=1<<len(self.rows);self.rows.append(row);piv[v.bit_length()]=(v,t^expr);expr=t
            self.rebuild.append(expr)
    def mul(self,x,y):
        z=0
        while y:
            if y&1:z^=x
            x<<=1;y>>=1
        return rem(z,self.p)
    def inv(self,x):
        check(x,'inverse zero');r=1
        for _ in range((1<<self.b)-2):r=self.mul(r,x)
        return r
    def decode(self,u):
        h=sum((q&u).bit_count()%2<<i for i,q in enumerate(self.rebuild));s=[(h>>(i*self.b))&self.mask for i in range(2*self.r)]
        # monic locator of least degree. Coefficient matrix is a Hankel matrix.
        for t in range(self.r+1):
            a=[s[j:j+t]+[s[j+t]] for j in range(len(s)-t)];row=0
            for c in range(t):
                i=next((i for i in range(row,len(a)) if a[i][c]),None)
                if i is None:break
                a[i],a[row]=a[row],a[i];k=self.inv(a[row][c]);a[row]=[self.mul(k,x) for x in a[row]]
                for i in range(len(a)):
                    if i!=row and (k:=a[i][c]):a[i]=[x^self.mul(k,y) for x,y in zip(a[i],a[row])]
                row+=1
            if row!=t or any(z[-1] for z in a[t:]):continue
            coeff=[a[i][-1] for i in range(t)];out=0;sy=0
            for i,col in enumerate(self.columns):
                y=1
                for x in reversed(coeff):y=self.mul(i,y)^x
                if not y:out|=1<<i;sy^=col
            if out.bit_count()==t and sy==h:return out
        return None

@lru_cache(maxsize=256)
def code(d,r):return Code(d,r)

def inverse(A,b):
    """One rational solution, free coordinates zero. Require consistency."""
    a=[list(map(Q,row))+[Q(v)] for row,v in zip(A,b)];n=len(A[0]) if A else 0;j=0;p=[]
    for c in range(n):
        i=next((i for i in range(j,len(a)) if a[i][c]),None)
        if i is None:continue
        a[i],a[j]=a[j],a[i];v=a[j][c];a[j]=[x/v for x in a[j]]
        for i in range(len(a)):
            if i!=j and (v:=a[i][c]):a[i]=[x-v*y for x,y in zip(a[i],a[j])]
        p.append(c);j+=1
    check(all(not row[-1] for row in a[j:]),'inconsistent');x=[Q(0)]*n
    for j,c in enumerate(p):x[c]=a[j][-1]
    return x

def independent_rows(K,h):
    # Extend a basis of evaluations from the zero row, one coordinate at a time.
    tests=[0]
    for j in range(h):
        keep=[];basis={}
        for u in tests+[i|(1<<j) for i in tests]:
            row=[Q(pm(u&k)) for k in K]
            for i in sorted(basis):
                if (v:=row[i]):row=[x-v*y for x,y in zip(row,basis[i])]
            i=next((i for i,x in enumerate(row) if x),None)
            if i is not None:
                basis[i]=[x/row[i] for x in row];keep.append(u)
        tests=keep
        if len(tests)==len(K):break
    check(len(tests)==len(K),'character basis');return tests

def learn_positive(d,r,query,cap=None):
    """Return coefficients on original variables, or None for overflow/invalid syndrome."""
    if not d:return {0:Q(query(0))} if query(0) else {}
    C=code(d,r);K={0:Q(query(0))} if query(0) else {}
    for j,b in enumerate(C.rows):
        if not K:break
        cols=list(K);dense=(1<<j)<=2*len(cols);rows=range(1<<j) if dense else independent_rows(cols,j);y=[]
        for u in rows:
            x=b
            for v in bits(u):x^=C.rows[v.bit_length()-1]
            y.append(query(x))
        if dense:
            for i in range(j):
                bit=1<<i
                for u in range(len(y)):
                    if not u&bit:y[u],y[u|bit]=y[u]+y[u|bit],y[u]-y[u|bit]
            diff=[Q(y[t])/(1<<j) for t in cols]
        else:diff=inverse([[pm(u&t) for t in cols] for u in rows],y)
        nxt={}
        for t,v in zip(cols,diff):
            for c,w in ((t,(K[t]+v)/2),(t|1<<j,(K[t]-v)/2)):
                check(w>=0,'positive spectrum');
                if w:nxt[c]=w
        K=nxt
        if cap is not None and len(K)>cap:return None
    out={}
    for u,w in K.items():
        t=C.decode(u)
        if t is None:return None
        out[t]=w
    return out

def cutoff(b):
    # dense rows > b plus the cut-polynomial constant at (0,0).
    l=(2*b+2).bit_length();h=(b*b).bit_length();return l+h,l

def mixed_weight(table,E,b):
    """Nonnegative cut table, at most b types. Return exact specified high weight."""
    m=len(table).bit_length()-1;q,l=cutoff(b);check(E.bit_count()>=q,'mixed rank');B=sum(list(bits(E))[:l]);A=((1<<m)-1)^B
    # Reflect exactly B coordinates before taking the ordinary Möbius transform.
    mix=zeta([-table[z^B] for z in range(1<<m)]);rows=[i for i in subs(A) if sum(bool(mix[i|j]) for j in subs(B))>b+1];check(len(rows)<=b,'false dense row')
    rhs=[mix[i|B] for i in subs(A)];mat=[[pm(B)*int(i==x)+pm(i)*int(i&~x==0) for x in rows] for i in subs(A)]
    return dict(zip(rows,inverse(mat,rhs))).get(E^B,Q(0))
