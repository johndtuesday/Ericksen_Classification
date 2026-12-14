"""Use parity and the rational parameter h on the crossed-pivot curve."""
import flint
from compute import *
from functools import lru_cache
P=flint.fmpq_poly
h=P([0,1])
bn=-2*(h-15);bd=(h-1)*(h+1)
sn=-(h-1)*(h+1)**2*(3*h+11);sd=2*(h-15)**2*(h-7)
parities={2:0,6:0,7:1,9:1,11:1,13:1,15:0}
def bridge(p):
    return K.from_dict({(i,0,0):v for i,v in enumerate(p.coeffs()) if v})
def ratio(n,d):return R(bridge(n),bridge(d))
@lru_cache(None)
def powers(i,I,j,J):
    return sn**i*sd**(I-i)*bn**j*bd**(J-j)
def evalpoly(f):
    ms=[(i,j//2,c) for (i,l,j),c in f.terms()];I=max(i for i,_,_ in ms);J=max(j for _,j,_ in ms)
    n=sum((c*powers(i,I,j,J) for i,j,c in ms),P([]))
    return n,sd**I*bd**J
def parity(f):
    return (next(iter(f.n.terms()))[0][2]-next(iter(f.d.terms()))[0][2])%2
def special(f,offset):
    if not f:return zero
    n0=next(iter(f.n.terms()))[0][2]%2;d0=next(iter(f.d.terms()))[0][2]%2
    assert all(j%2==n0 for (_,_,j),_ in f.n.terms()) and all(j%2==d0 for (_,_,j),_ in f.d.terms())
    assert (n0+offset-d0)%2==0
    exp=(n0+offset-d0)//2
    n,d=evalpoly(f.n);e,g=evalpoly(f.d)
    if exp>=0:return ratio(n*g*bn**exp,d*e*bd**exp)
    return ratio(n*g*bd**(-exp),d*e*bn**(-exp))
def specialize(raw):
    out={}
    for i,(q,c,d) in raw.items():
        terms=q|c
        p=0
        if terms:
            m,f=next(iter(terms.items()));p=(parity(f)+sum(parities[j] for j in m))%2
        def conv(pol):
            r={}
            for m,v in pol.items():
                z=special(v,sum(parities[j] for j in m)-p)
                if z:r[m]=z
            return r
        out[i]=(conv(q),conv(c),special(d,-p))
    return out
def direction():
    return {j:special(vv[j],-parities[j]) for j in free}
