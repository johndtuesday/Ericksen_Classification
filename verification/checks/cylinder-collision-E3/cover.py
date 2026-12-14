"""Compare the quartic certificates and reflected cylinder readings using the two symmetric parameters."""
from pathlib import Path
import sympy as S
import json
s,b,a,r,t=S.symbols('s b a r t')
def monic(f):
    return S.Poly(f,r,t,domain=S.QQ).monic().as_expr()
def sym(st):
    p=S.Poly(S.sympify(st.replace('^','**')),a)
    if p.degree()==1 and p.TC()==0:return 1
    assert all(m[0]%2==0 for m,_ in p.terms())
    f=sum(c*b**(m[0]//2) for m,c in p.terms())
    if f in (s,b+1,s*b+1):return 1
    z=S.cancel(f.subs(s,r/b**2))
    val=S.rem(z.as_numer_denom()[0],b*b-t*b+r,b)
    den=S.rem(z.as_numer_denom()[1],b*b-t*b+r,b)
    v=S.cancel(val/den);assert b not in v.free_symbols,(f,v)
    return monic(v)
def factors(file):
    return {sym(v) for v in json.loads(Path(file).read_text())['denominators']}-{1}
def reflect(f):
    p=S.factor(S.cancel(f.subs({r:1/r,t:t/r},simultaneous=True)).as_numer_denom()[0])
    return monic(p)
units={monic(x) for x in [r,r-1,5*r+t-3,3*r-t-5,r+t+1]}
def prove(groups,exclude,verbose=True):
    """Check low-degree pair intersections; remove only a stated common unit locus."""
    ff=sorted(set.union(*groups),key=str);q=tuple(tuple(ff.index(f) for f in g) for g in groups)
    from itertools import product
    from functools import lru_cache
    residual=[]
    @lru_cache(None)
    def gro(ind):
        return S.groebner([ff[i] for i in ind],t,r,order='lex',domain=S.QQ)
    def visit(ind):
        # Moving line with one factor from every genuine failure set.
        ix=next((g for g in q if not set(ind).intersection(g)),None)
        G=gro(ind) if ind else []
        if G and G[0]==1:return
        if not ix:
            if len(G)<=1:
                residual.append((ind,G));return
            univ=next((g for g in G if t not in g.free_symbols),None)
            if univ is None:
                residual.append((ind,G));return
            # Saturate by nonvanishing conditions, using a new variable; zero-dimensional input is small.
            v=S.Symbol('v')
            for unit in exclude:
                if G.reduce(unit)[1]==0:return
            rr=S.prod(set(G.reduce(f)[1] for f in exclude))
            sat=S.groebner([*G,1-v*rr],v,t,r,order='lex',domain=S.QQ)
            if sat[0]!=1:residual.append((ind,[x for x in sat if v not in x.free_symbols]))
            return
        for i in sorted(ix):visit(tuple(sorted(set(ind)|{i})))
    visit(())
    if verbose:
        print('surviving intersections',len(residual))
        for ind,g in residual:print(ind,g)
    return residual

def check_ordinary_cover():
    pivot=monic(3*r*r-r*t-10*r-t+3)
    exclude=units|{pivot}
    groups=[factors(n)-exclude for n in ['certA.json','certB.json']]
    groups += [{reflect(f) for f in group} for group in groups]
    assert not prove(groups,exclude)
    print('All four quartic readings cover the ordinary chart.')
