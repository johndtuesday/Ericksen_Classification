"""Check the original simple-root approach separately from the moving-angle proof."""
import sys,json
from pathlib import Path
root=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(root))
import sympy as sp
from build import co,R,K,k,b,sn,sd,un,ud
from replay import unpack
s,u,b0,k0=sp.symbols('s u b k')
x,y=sp.symbols('x y')
H=(s-u)*(u-1)
I=s**3+s*s*u*u+8*s*s*u-10*s*s-10*s*u*u+8*s*u+s+u*u
E=4*s*s*H*b0**4-s*(s-1)*(s*u+4*s-4*u*u-u)*b0**3-I*b0*b0-(s-1)*(s*u-4*s+4*u*u-u)*b0+4*H
P=b0*k0+2*k0+3
Q=b0*k0+2*b0-1
S=(b0*k0+b0-2)*P/(b0*Q*(2*b0*k0+k0-3));U=P/(b0*k0*k0*Q)
assert sp.cancel(E.subs({s:S,u:U},simultaneous=True))==0
assert sp.cancel(E.subs({s:1/s,u:1/u,b0:s*b0},simultaneous=True)-E/(s*u*u))==0
disc=sp.discriminant(E,b0)
large=sp.cancel(disc/(s*s*u*u*(s-1)**6*(s-u*u)**2))
for S0,U0 in [(1+x,1+x+y),(1+x+y,1+x),(1+x,1/(1+y))]:
    P0=sp.Poly(sp.cancel(large.subs({s:S0,u:U0},simultaneous=True)).as_numer_denom()[0],x,y)
    assert min(P0.coeffs())>0
for sv,uv in [(2,3),(5,2),(3,2),(2,sp.Rational(1,2))]:
    assert sp.Poly(E.subs({s:sv,u:uv}),b0).count_roots(-sp.oo,sp.oo)==4
print('Rational E4 chart, ruler reversal, and four real b-roots on the positive chambers verified.')
cert=json.loads((root/'certificates/ordinary_quartic.json').read_text())
rows=co.normal_data({i for i,j,n,d in cert['weights']})
low={};fourth=R(0)
for i,j,n,d in cert['weights']:
    q,c,v=rows[i];w=unpack(n,d)
    if j:
        slot=co.free[j-1]
        poly={tuple(sorted(m+(slot,))):z for m,z in q.items()}
        debt=co.vv[slot]*co.evaluate(c,co.vv)
    else:poly=q|c;debt=v
    low=co.add(low,co.scale(poly,w));fourth+=debt*w
assert not low and not (fourth-1)
print('Generic E4 chart: fourth-order witness equals one on the candidate ray.')
