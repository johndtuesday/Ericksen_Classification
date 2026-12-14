"""Evaluate a rational coefficient at u=s(b-1)/(sb-1) on the positive-sign pivot."""
from confluent import *
from itertools import combinations_with_replacement
lin=[0,7,18,40,52,55,79]
def plus(v):
 if not v:return zero
 by=lambda p:{(i,j,k):c for (i,j,k),c in p.terms()}
 # G+ = 0 gives u=s(b-1)/(sb-1).
 def ev(p):
    terms=by(p);n=max(j for i,j,k in terms)
    ans=K.constant(0)
    for (i,j,k),c in terms.items():ans+=c*S**(i+j)*A**k*(B-1)**j*(S*B-1)**(n-j)
    return ans,(S*B-1)**n
 nn,dd=ev(v.n);nd,de=ev(v.d);assert nd
 return R(nn*de,dd*nd)
