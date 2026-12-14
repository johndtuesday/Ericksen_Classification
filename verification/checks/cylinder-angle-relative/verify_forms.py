"""Verify the two-amplitude normal form, exceptional divisors and overlap of the two cuts."""
from pathlib import Path
from functools import lru_cache
import json
import flint
import sympy as sp
from symbolic import R, K, A, S, U
from derive import add, sub, scale, mul
from analyze import bform, canon, par, s, u, a, b


def load(path):
    doc=json.loads(Path(path).read_text())
    return {key:R(*(flint.fmpq_mpoly(t,K) for t in pair)) for key,pair in doc['forms'].items()}


def check_normal_form():
    form=load('forms.json')
    plane=load('plane_forms.json')
    M=plane.pop('M')
    assert not (M-R(U-1,S-U))
    x,y,w,t=({(i,):R(1)} for i in (2,6,7,15))
    T=sub(add(t,scale(w,R(A))),y,1)
    q=add(add(mul(x,x),scale(mul(x,T),form['B'])),scale(mul(T,T),form['C']))
    c=mul(mul(T,T),add(x,scale(T,form['k'])))
    @lru_cache(None)
    def reduce_monomial(m):
        if m.count(6)<2:return {m:R(1)}
        n=list(m);n.remove(6);n.remove(6)
        return scale(reduce_monomial(tuple(sorted(n+[7,7]))),M)
    for key,expression in [('q',q),('c',c)]:
        raw={tuple(map(int,k.split('_')[1:])):v for k,v in plane.items() if k.startswith(key+'_')}
        residue={}
        for m,v in sub(expression,raw,1).items():
            residue=add(residue,scale(reduce_monomial(m),v))
        assert not residue
    print('Full four-variable quadratic and cubic agree modulo y^2-Mw^2.')


def check_factors():
    doc=json.loads(Path('forms.json').read_text())
    plane=json.loads(Path('plane_forms.json').read_text())
    def expr(k):
        n,d=(bform(par(v)) for v in doc['forms'][k]);return n/d
    @lru_cache(None)
    def rational(f):
        if f==s:return R(S)
        if f==u:return R(U)
        if f==b or f==sp.Symbol('z'):return R(A)
        if f.is_Number:return R(flint.fmpq(int(f.p),int(f.q)))
        if f.is_Add:return sum((rational(v) for v in f.args),R(0))
        if f.is_Mul:
            out=R(1)
            for v in f.args:out=out*rational(v)
            return out
        if f.is_Pow:
            v=rational(f.base);e=int(f.exp)
            if e<0:v=1/v;e=-e
            return R(v.n**e,v.d**e)
        raise TypeError(f)
    def check(f):assert not rational(f)
    P=s*(u-1);Q=s-u;H=Q*(u-1)
    gp=P*b+Q;gm=P*b-Q;D0=s*H*b**2-(s-1)*(s-u**2)*b/3-H
    e3=s**2*(u-1)*b**3-s*(s*u+4*s-4*u-1)*b**2/3-(s**2+4*s*u-4*s-u)*b/3+Q
    e4=s**2*H*b**4-s*(s-1)*(s*u+4*s-4*u**2-u)*b**3/4-(s**3+s**2*u**2+8*s**2*u-10*s**2-10*s*u**2+8*s*u+s+u**2)*b**2/4-(s-1)*(s*u-4*s+4*u**2-u)*b/4+H
    kden=bform(par(doc['forms']['k'][1]))
    L=sp.cancel(kden/(u*(s-1)*b))
    Q2=s*H*b**2-(s**2*u+3*s**2+3*s*u**2-14*s*u+3*s+3*u**2+u)*b/3+H
    Qalt=s*Q*b**2+(s**2+3*s*u-3*s-u)*b-3*Q
    B,C,k,O=[expr(key) for key in ('B','C','k','obstruction')]
    check(B-2*(s-1)*gp/(3*D0));check(C-gm*gp/(3*u*b*D0))
    check(O-(k*k-B*k+C));check(O-4*gm*D0*e3*e4/(9*(u*(s-1)*b*L)**2))
    check((B*B-4*C)*u*b*D0**2+4*H*gp*e3/3)
    # Full list of angle-dependent localizations used in the explicit membership identities.
    def pivots(doc):
        return {canon(bform(par(x))) for xs in doc['factors'].values() for x in xs if x!='a' and 'a' in x}
    base={canon(f) for f in [gp,gm,Q*b-(u-1),D0,Q2,L]}
    assert pivots(plane)==base|{canon(Q*b+(u-1))}
    assert pivots(doc)==base|{canon(Qalt)}
    allunits={canon(f) for f in [s,u,s-1,u-1,Q]}
    for dc in (doc,plane):
        assert {canon(par(x)) for xs in dc['factors'].values() for x in xs if 'a' not in x} <= allunits
    M=(u-1)/Q
    G=s+1/s+2*(u+1/u)+2*(s/u+u/s)-10
    check(Qalt.subs(b,-M)*Q+s*u*G)
    factors=[gp,gm,Q*b-(u-1),D0,Q2,L,e3,e4]
    lc=[P,P,Q,s*H,s*H,s**2*H,s**2*(u-1),s**2*H]
    for f,l in zip(factors,lc):check(sp.Poly(f,b).LC()-l)
    assert sum(sp.degree(f,b) for f in factors)==18
    check(sp.resultant(e4,e3,b)-s**4*(s-1)**6*Q**3*(s-u**2)**2*(u-1)**3/5184)
    z=sp.Symbol('z')
    e3z=u*(u-1)*(z+1)*(3*z**2-(u+8+1/u)*z+3)/3
    e4z=u*(u-1)**2*(z+1)**2*(4*z**2-(u+10+1/u)*z+4)/4
    check(e3.subs({s:u**2,b:z/u})-e3z);check(e4.subs({s:u**2,b:z/u})-e4z)
    U0=sp.expand(e3).coeff(u,0);U1=sp.expand(e3).coeff(u,1)
    check(sp.resultant(U1,U0,b)+64*s**5*(s-1)**5/81)
    check(U1-(b*s+1)*(3*b*b*s-b*s+b-3)/3)
    check(U0+s*(b+1)*(3*b*b*s+b*s-b-3)/3)
    for f,deg,weight in [(e4,4,4),(L,4,4),(bform(par(doc['forms']['k'][0])),5,6)]:
        coef=sp.Poly(f,b)
        for i in range(deg//2+1):
            check(coef.nth(deg-i)-s**weight*coef.nth(i).subs({s:1/s,u:u/s},simultaneous=True))
    for f in (e3,e4):
        ff=sp.factor_list(f.subs(b,a*a))[1]
        assert len(ff)==1 and ff[0][1]==1
    for Uval,aval,want in [(7,430,[True,False]),(9,196,[False,True])]:
        def zero(f):
            p,q=map(int,sp.factor(f.subs({s:4,u:Uval,b:aval**2})).as_numer_denom())
            assert q%1009
            return p%1009==0
        assert [zero(f) for f in (e3,e4)]==want
        assert not any(zero(f) for f in factors[:-2]+[Qalt,Q*b+u-1])
    print('Resultant, discriminant, two exceptional factors, complete pivot lists and 38-angle bound verified.')
    print('Unique progression collision, global rational parametrization of E3, irreducibility and both quartic witnesses verified.')


if __name__=='__main__':
    check_normal_form()
    check_factors()
