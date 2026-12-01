"""Adversarial transcript and saturation tests, independent of planted answers."""
from solver import *
from demix import top
from spectra import code
from verify import one
# Full coefficient ambiguity must survive below the log cutoff.
for n in (5,7):
    U=(1<<n)-1;A=(1<<(n//2))-1;B=U^A;P=Counter({A|t:pm(t) for t in subs(B)})
    for t in subs(A):P[B|t]-=pm(t)
    H=Counter({t:v for t,v in P.items() if v>0});J=Counter({t:-v for t,v in P.items() if v<0});tab=[-cut(H,s) for s in range(U+1)];check(all(tab[s]==-cut(J,s) for s in subs(U)),'ambiguous oracle');b=max(len(H),len(J));I=top(tab,b,b+1);check(I is not None and I[0]<=min(H[U],J[U])<max(H[U],J[U])<=I[1],'ambiguous interval')
print('ambiguous degree 5 and 7 tables retained both physical top values',flush=True)
# d > syndrome length: force aliasing of some high frequencies, and overflow.
d=85;q=4;b=1;U=(1<<d)-1;C=code(d,q);check(len(C.rows)<d,'actual aliasing');st=Counter();T=witness(lambda s:int(bool(s) and s!=U),list(bits(U)),b,q,st);check(T.bit_count()==q,'aliased long edge detected');print('85-vertex alias/overflow stress PASS, syndrome dimension',len(C.rows),flush=True)
# Exercise saturation, real collisions, and exact agreement at a non-integral threshold.
st=Counter()
for n,k,H in ((7,Q(7,4),{127:1}),(7,Q(11,4),{127:Q(3,2),31:Q(9,7),3:Q(5,4)}),(6,4,{31:Q(17,5),47:Q(6,5),7:1}),(5,3,{e:2 for e in subs(31) if e.bit_count()==4})):
    one(n,k,Counter(H),st)
print('extra capped-certificate cases PASS',dict(st),flush=True)
