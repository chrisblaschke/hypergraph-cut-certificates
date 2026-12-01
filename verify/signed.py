"""Generic signed sparse Walsh recovery (not needed on hypergraph marginals)."""
from spectra import modulus,rem,bits,pm,check,val
from fractions import Fraction as Q

def mul(x,y,p):
    z=0
    while y:
        if y&1:z^=x
        x<<=1;y>>=1
    return rem(z,p)
def walsh(y):
    h=(len(y)-1).bit_length()
    for j in range(h):
        b=1<<j
        for u in range(len(y)):
            if not u&b:y[u],y[u|b]=y[u]+y[u|b],y[u]-y[u|b]
    return {i:Q(v)/len(y) for i,v in enumerate(y) if v}
def learn(d,u,f):
    if not u:return {}
    h=max(1,(d*u*(u-1)//2).bit_length());m=1<<h;p=modulus(h);best=None
    for t in range(m):
        cols=[];z=1
        for i in range(d):cols.append(z);z=mul(z,t,p)
        masks=[sum(1<<i for i,c in enumerate(cols) if (c&y).bit_count()%2) for y in range(m)]
        ans=walsh([f(y) for y in masks]);
        if best is None or len(ans)>len(best[1]):best=(masks,ans)
        if len(ans)==u:break
    masks,ans=best;ids={t:0 for t in ans}
    for i in range(d):
        shifted=walsh([f(y^(1<<i)) for y in masks]);check(shifted.keys()==ans.keys(),'hash isolation')
        for t,a in ans.items():
            check(abs(a)==abs(shifted[t]),'sign read');ids[t]|=(a!=shifted[t])<<i
    return {ids[t]:a for t,a in ans.items()}
if __name__=='__main__':
    P={0:-3,3:Q(7,5),5:3,32:-3,16:Q(-7,5)};check(learn(7,7,lambda s:val(P,s))==P,'signed recovery with cancellations');print('signed interpolation PASS')
