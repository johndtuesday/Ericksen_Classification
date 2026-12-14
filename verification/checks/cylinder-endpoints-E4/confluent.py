"""Cancel one disappearing linear row on G_minus before taking the relative quadratics.

Slot 14 remains free on the six-row graph. Every other residual linear term
is a scalar multiple of this slot. Archive the denominators in the original
three-parameter field before restricting to the pivot divisor.
"""
from relative import *
from functools import lru_cache
from math import comb
import flint
B=A*A
@lru_cache(None)
def pw(i,j):return (S*(B+1))**i*(S*B+1)**j
def evpoly(p):
    by={}
    for (i,j,k),c in p.terms():by.setdefault(j,{})[(i,0,k)]=c
    m=max(by,default=0)
    return sum((K.from_dict(dic)*pw(j,m-j) for j,dic in by.items()),K.constant(0)),(S*B+1)**m
def ev(v):
    if not v:return zero
    n,d=evpoly(v.n);e,f=evpoly(v.d)
    assert e
    return R(n*f,d*e)
PIV=[0,7,18,40,44,192]
NORMAL=[3,5,10,12,13,16]
def cof(ids,cuts=(),audit=None):
    ids=sorted(set(ids)|set(PIV)|{52})
    raw={i:jets(v,None)[:2] for i,v in necessary(ids).items()}
    linear={i:{m[0]:c for m,c in l.items()} for i,(l,q) in raw.items()}
    # Solve exactly the six linear equations, keeping slot 14 free.
    tri=basis({i:{j:r for j,r in linear[i].items() if j in NORMAL} for i in PIV})
    for j in sorted(tri,reverse=True):
        r,w=tri[j]
        for l in sorted(tri):
            if l>=j:break
            h,v=tri[l];cf=h.get(j,zero)
            if cf:tri[l]=sub(h,r,cf),sub(v,w,cf)
    free=[j for j in range(2,17) if j not in NORMAL]
    y={j:{(j,):one} for j in free}
    for j,(r,w) in tri.items():
        z={}
        for i,c in w.items():z=sub(z,{(v,):w for v,w in linear[i].items() if v in free},c)
        y[j]=z
    rep=substitution(y)
    L={i:rep(v[0]) for i,v in raw.items()}
    assert L[52] and all(set(l)<={(14,)} for l in L.values())
    ratios={i:(l[(14,)]/L[52][14,] if l else zero) for i,l in L.items()}
    if audit is not None:
        for val in [*ratios.values(),*(c for r,w in tri.values() for c in w.values())]:
            audit.update(str(p/p.leading_coefficient()) for p,n in val.d.factor()[1])
    quot={i:ev(v) for i,v in ratios.items()}
    print('regularized',len(quot),'rows',flush=True)
    for y0 in y.values():
        for m,v in list(y0.items()):y0[m]=ev(v)
    rep=substitution(y);rawq={i:rep({m:ev(c) for m,c in q.items()}) for i,(l,q) in raw.items()}
    nrm={}
    for j,(r,w) in tri.items():
        nrm[j]={}
        for i,c in w.items():nrm[j]=sub(nrm[j],rawq[i],ev(c))
    Q={}
    for i,q in rawq.items():
        for j,c in nrm.items():q=add(q,scale(c,ev(linear[i].get(j,0))))
        Q[i]=q
    return {i:sub(q,Q[52],quot[i]) for i,q in Q.items()},y,tri
