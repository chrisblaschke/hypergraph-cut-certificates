"""Execute polynomial-bit ellipsoid LP, including negative feasibility cases."""
from solver import solve,cut,lp,check,Q
from bitlp import solve as bit_solve
for A,b,ok in (([[1,0],[0,1],[1,1]],[1,1,2],True),([[1,0],[0,1],[1,1]],[1,1,Q(2001,1000)],False),([[1,1],[1,2]],[Q(2,3),Q(5,6)],True),([[1,1],[1,2]],[1,3],False)):
    x=bit_solve(A,b,len(A[0]));check((x is not None)==ok,'rational LP decision')
print('exact ellipsoid feasible/infeasible near-boundary tests PASS',flush=True)
# Full projected LP, not a physical edge enumerator.
E=[3,5,6,7];H={7:1,3:2};J=lp(E,[[int(bool(e&s and e&~s)) for e in E] for s in (1,2,3)],[cut(H,s) for s in (1,2,3)],3,'ellipsoid');check(all(cut(H,s)==cut(J,s) for s in range(8)),'projected LP')
for k,H in ((3,{7:Q(6,5),3:1}),(2,{63:1}),(4,{15:1,3:2})):
    n=max(H).bit_length();J=solve(n,k,lambda s:cut(H,s),backend='ellipsoid');check(all(min(k,cut(H,s))==min(k,cut(J,s)) for s in range(1<<n)),'full ellipsoid-backed certificate')
print('projected LP and three end-to-end ellipsoid-backed certificates PASS',flush=True)
