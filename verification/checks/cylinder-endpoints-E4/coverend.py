"""Compute a necessary gap projection for simultaneous endpoint witness failure.

Each factor group is a union of potential poles of one complete certificate.
Intersect the pairwise necessary lists and then impose the same stretch u
at every remaining gap. Denominator zeros are candidates only.
"""
from pathlib import Path
import sympy as f,flint,json,sys
from symbolic import K
h,u,s=f.symbols("h u s")
def intern(z):
 return f.Poly(z,h,u,domain=f.QQ).monic().as_expr()
def fails(path):
 if not isinstance(path,Path):path=Path(path)
 rec=json.loads(path.read_text())
 factors=set()
 for j,n,terms in rec['powers']:
    for i,m,v,w in terms:
        for g,e in flint.fmpq_mpoly(w,K).factor()[1]:factors.add(str(g/g.leading_coefficient()))
 fs=set()
 for st in factors:
    z=f.sympify(st.replace('^','**'))
    for g,n in f.factor_list(z.subs(s,1+h*(u-1)))[1]:
        if g.free_symbols:fs.add(intern(g))
 units={intern(i) for i in [h,h-1,u,u-1,1+h*(u-1)]}
 return fs-units
def cover(paths):
 gs=[fails(p) for p in paths]
 print('groups',[(len(v),sum(u in z.free_symbols for z in v)) for v in gs],flush=True)
 cache={}
 def resultant(g1,g2):
    key=tuple(sorted([g1,g2],key=str))
    if key not in cache:
        if u not in g1.free_symbols or u not in g2.free_symbols:raise ValueError
        cache[key]=f.factor_list(f.resultant(g1,g2,u))[1]
    return cache[key]
 # A common finite point either hits a vertical factor in one of each pair or is in their mixed-factor intersection.
 candidates=None
 for i,g1 in enumerate(gs):
    for g2 in gs[:i]:
        hfs={z for z in g1|g2 if u not in z.free_symbols}
        if any(z in g1 for z in g2 if u in z.free_symbols):continue
        for g in g1:
            if u not in g.free_symbols:continue
            for z in g2:
                if u in z.free_symbols:hfs.update(intern(v) for v,n in resultant(g,z) if v.free_symbols)
        candidates=hfs if candidates is None else candidates & hfs
 print('common gap factors', sorted(candidates or [],key=str),flush=True)
 assert candidates=={h,h-1,h-2}
 rs=[]
 for g in sorted(candidates or [],key=str):
    if g in [h,h-1]:continue
    # Work at one root of the irreducible gap factor; every conjugate follows.
    def rem(z):return f.Poly(z,h).rem(f.Poly(g,h)).as_expr()
    pols=[]
    for group in gs:
       if g in group:continue
       z=rem(f.prod(rem(v) for v in group if u in v.free_symbols))
       pols.append(z)
       if not z.free_symbols.intersection({u}):break
    if not pols:rs.append((g,'all'));continue
    G=f.groebner([g]+pols,u,h,order='lex',domain=f.QQ)
    if list(G)==[1]:continue
    # Saturate by admissibility u and normalized s; h is already simple here.
    t=f.Dummy('v'); H=f.groebner(list(G)+[1-t*u*(u-1)*(1+h*(u-1))],t,u,h,order='lex',domain=f.QQ)
    if list(H)!=[1]:rs.append((g,[v for v in H if t not in v.free_symbols]))
 print('residual',rs,flush=True);return rs
if __name__=='__main__':cover(sys.argv[1:])
