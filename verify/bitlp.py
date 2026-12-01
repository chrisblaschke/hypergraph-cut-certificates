"""Rational, polynomial-bit LP backend for nonnegative Ax=b,x>=0.
A bounded positive orthant slice; all entries of A nonnegative. No simplex,
support enumeration, or floating-point accept/reject. Use as a reference, not
as a production optimizer. Even the basic central-cut bound is quite slow.
"""
from fractions import Fraction as Q
from math import factorial,isqrt,lcm
from spectra import inverse,check

def sq_up(v,d):
    # u >= sqrt(v), relative error <= 1/(100 d^2).
    k=(v.numerator.bit_length()-v.denominator.bit_length()-2)//2-(100*d*d).bit_length();step=Q(2)**k;t=v/(step*step)
    return (isqrt(t.numerator//t.denominator)+1)*step

def floor_grid(x,h):return Q((x.numerator<<h)//x.denominator,1<<h)

def feasible(E,b,d):
    if not d:return not any(b)
    if d==1:
        w=next((Q(t,a[0]) for a,t in zip(E,b) if a[0]),Q(0));return w>=0 and all(a[0]*w==t for a,t in zip(E,b))
    # Cheap, exact certificates before the long iteration bound on wider systems.
    if d>3:
        m=[list(map(Q,a))+[Q(t)] for a,t in zip(E,b)];piv=[];j=0
        for c in range(d):
            i=next((i for i in range(j,len(m)) if m[i][c]),None)
            if i is None:continue
            m[i],m[j]=m[j],m[i];w=m[j][c];m[j]=[v/w for v in m[j]]
            for i in range(len(m)):
                if i!=j and (w:=m[i][c]):m[i]=[v-w*y for v,y in zip(m[i],m[j])]
            piv.append(c);j+=1
        if any(a[-1] for a in m[j:]):return False
        if all(a[-1]>=0 for a in m[:j]):return True
        if len(piv)==d or any(all(x>=0 for x in a[:-1]) and a[-1]<0 for a in m):return False
    A=max([1]+[abs(w) for a in E for w in a]);U=1+max([0]+[abs(t) for t in b]);check(all(any(a[j]>0 for a in E) for j in range(d)),'unbounded column')
    # Clear denominators before calling. Integral rows and nonnegativity imply 0<=x<=U.
    eye=[[int(i==j) for j in range(d)] for i in range(d)];rows=E+[[-x for x in a] for a in E]+eye+[[-x for x in a] for a in eye];bound=b+[-t for t in b]+[U]*d+[0]*d
    eps=Q(1,2*factorial(d+1)*A**(d+1));rho=eps/(d*A);R=(d+1)*(U+1);N=8*(d+1)*d*(2+(int(R/rho)+1).bit_length());sg=Q(1,100*d*d)
    H=[[Q(w*R*R) for w in a] for a in eye];c=[Q(0)]*d
    for it in range(N):
        g=next((a for a,t in zip(rows,bound) if sum(x*y for x,y in zip(a,c))>t+eps),None)
        if g is None:return True
        if not any(g):return False
        p=[sum(x*y for x,y in zip(row,g)) for row in H];v=sum(x*y for x,y in zip(g,p));check(v>0,'shape')
        if v<rho*rho*sum(x*x for x in g):return False  # already thinner than the promised ball
        gap=sum(x*y for x,y in zip(g,c))-bound[rows.index(g)]-eps
        if gap>0 and gap*gap>v:return False  # the whole retained ellipsoid violates this row
        u=sq_up(v,d);h=2*(it+1)+(2000*d**4).bit_length()+5;delta=Q(1,1<<h)
        c=[floor_grid(x-y/((d+1)*u),h) for x,y in zip(c,p)];sc=Q(d*d,d*d-1)*(1+2*sg)**2
        H=[[floor_grid(sc*(H[i][j]-Q(2,d+1)*p[i]*p[j]/v),h)+(d*delta if i==j else 0) for j in range(d)] for i in range(d)]
    return False

def solve(A,b,n):
    check(len(A)==len(b) and all(len(a)==n and all(x>=0 for x in a) for a in A),'nonnegative matrix dimensions');E=[];y=[]
    for a,t in zip(A,b):
        row=[Q(x) for x in a]+[Q(t)];m=lcm(*(x.denominator for x in row));z=[int(x*m) for x in row];E.append(z[:-1]);y.append(z[-1])
    idx=[j for j in range(n) if any(a[j] for a in E)];sub=lambda I:[[a[j] for j in I] for a in E]
    # A nonnegative echelon solution is already basic; avoid deleting its basis.
    if len(idx)>3:
        try:quick=inverse(sub(idx),y)
        except RuntimeError:return None
        if all(v>=0 for v in quick):
            ans=[Q(0)]*n
            for j,v in zip(idx,quick):ans[j]=v
            return ans
    if not feasible(sub(idx),y,len(idx)):return None
    for j in idx.copy():
        trial=[i for i in idx if i!=j]
        if feasible(sub(trial),y,len(trial)):idx=trial
    out=[Q(0)]*n
    for j,v in zip(idx,inverse(sub(idx),y)):out[j]=v
    check(all(x>=0 for x in out) and all(sum(x*y for x,y in zip(a,out))==t for a,t in zip(A,b)),'exact basic LP certificate');return out
