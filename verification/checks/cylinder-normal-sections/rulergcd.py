"""Intersect complete generic-proof failure sets in the four equivalent readings of one cylinder."""
import contextlib,io
from fractions import Fraction
import flint
import local
from functools import lru_cache
@lru_cache(None)
def factors(s,u):
    local.init(0);local.bad={}
    raw=local.make_raw(s,u,0,4)
    with contextlib.redirect_stdout(io.StringIO()):
        assert local.calc(raw,local.Fr(local.pp([0,1])),local.Fr,4)
    return [flint.fmpq_poly([flint.fmpq(c) for c in mon]) for mon in local.bad.values()]
def common(s,u):
    s,u=Fraction(s),Fraction(u);x=flint.fmpq_poly([0,1]);G=None
    for rev,inv in [(0,0),(1,0),(0,1),(1,1)]:
        S,U=(1/s,1/u) if inv else (s,u)
        if rev:S,U=1/S,U/S
        fs=factors(S,U)
        prod=flint.fmpq_poly([1])
        # Push the entire finite pivot locus to b=a^2, then apply b->s*b on ruler reversal,
        # and b->1/b on swapping plane labels. Work on the torus; axes checked separately.
        for f in fs:
            mult=f*f(-x)
            assert all(not mult[j] for j in range(1,mult.degree()+1,2))
            b=flint.fmpq_poly([mult[j] for j in range(0,mult.degree()+1,2)])
            if rev:b=flint.fmpq_poly(list(reversed(b.coeffs())))
            if inv:b=b(flint.fmpq(s.numerator,s.denominator)*x)
            prod*=b
        while prod.degree()>0 and not prod[0]:prod=prod//x
        prod=prod//prod.gcd(prod.derivative());prod/=prod.leading_coefficient()
        G=prod if G is None else G.gcd(prod)
        print('axis reading',s,u,'swap',rev,'inverse',inv,'failure degree',prod.degree(),'shared degree',G.degree(),flush=True)
    print('shared factors',G.factor(),flush=True);return G
if __name__=='__main__':
    import sys
    common(*map(Fraction,sys.argv[1:3]))
