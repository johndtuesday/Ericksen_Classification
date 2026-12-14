"""Regenerate the characteristic-zero binary rows and check the scalar resultant."""
from fractions import Fraction
import contextlib,io
import sympy as sp
import local
import os
def check():
    os.environ['BINARY_FORMS']='1'
    local.init(0);local.bad={};raw=local.make_raw(Fraction(4),Fraction(7),0,4)
    report={}
    assert local.calc(raw,local.Fr(local.pp([0,1])),local.Fr,4,report=report)
    a=sp.symbols('a');b=a*a
    D=8*b*b-5*b-2
    B=2*(1-8*b)/(3*D);C=(1-64*b*b)/(21*b*D)
    L=288*b**4-484*b**3-38*b*b+149*b+18
    N=1536*b**5-1984*b**4-616*b**3+613*b*b+178*b+12
    k=N/(7*b*L)
    rhs=3*(4*b-3)*(8*b+1)*D*(24*b*b+13*b+1)*(128*b**4-212*b**3-11*b*b+67*b+8)/(49*b*b*L**2)
    def sym(v):
        def poly(f):
            return sum(sp.Rational(str(c))*a**i for i,c in enumerate(f.coeffs()))
        return poly(v.n)/poly(v.d)
    expected=[(report['conic'],{(2,2):1,(2,15):B,(15,15):C}),
              (report['cubic'],{(2,15,15):1,(15,15,15):k})]
    for row,known in expected:
        assert row.keys()==known.keys()
        assert all(sp.cancel(sym(v)-known[m])==0 for m,v in row.items())
    assert sp.cancel(k*k-B*k+C-rhs)==0
    print('binary scalar resultant factorization verified')
if __name__=='__main__':check()
