"""Endpoint relative quadratics, with the mixing parameter kept free during linear cancellation.

After five normal slots are solved, rows 7 and 79 span all residual linear
forms. Only their cancellation ratios and the inverse normal block need to
be regular at the endpoint. The replay checks these original denominators.
"""
from relative import *
import flint
PIV=[0,18,40,52,55];NR=[5,7,8,10,12];DORM=[7,79]
def evp(p):return K.from_dict({(i,j,0):c for (i,j,k),c in p.terms() if k==0})
def ev(v):
 if not v:return zero
 n,d=evp(v.n),evp(v.d);assert d
 return R(n,d)
def end(ids,audit=None):
    ids=sorted(set(ids)|set(PIV+DORM))
    raw={i:jets(v,None)[:2] for i,v in necessary(ids).items()}
    linear={i:{m[0]:c for m,c in l.items()} for i,(l,q) in raw.items()}
    T=basis({i:{j:r for j,r in linear[i].items() if j in NR} for i in PIV})
    for j in sorted(T,reverse=True):
        r,w=T[j]
        for l in sorted(T):
            if l>=j:break
            h,v=T[l];cf=h.get(j,0)
            if cf:T[l]=sub(h,r,cf),sub(v,w,cf)
    free=[j for j in range(2,17) if j not in NR]; y={j:{(j,):one} for j in free}
    for j,(r,w) in T.items():
        z={}
        for i,c in w.items():z=sub(z,{(v,):w for v,w in linear[i].items() if v in free},c)
        y[j]=z
    rep=substitution(y);ls={i:rep(v[0]) for i,v in raw.items()}
    el=basis({i:ls[i] for i in DORM});assert sorted(el)==[(14,),(16,)]
    W={i:solve(el,rr) for i,rr in ls.items()}
    save=[c for r,w in T.values() for c in w.values()]+[c for w in W.values() for c in w.values()]
    if audit is not None:
        for den in {str(v.d):v.d for v in save}.values():
            g=evp(den);assert g
            audit.update(str(f/f.leading_coefficient()) for f,n in g.factor()[1])
    y={j:{m:ev(c) for m,c in z.items()} for j,z in y.items()}
    rep=substitution(y);rq={i:rep({m:ev(c) for m,c in q.items()}) for i,(l,q) in raw.items()};nrm={}
    for j,(r,w) in T.items():
        nrm[j]={}
        for i,c in w.items():nrm[j]=sub(nrm[j],rq[i],ev(c))
    Q={}
    for i,q in rq.items():
        for j,c in nrm.items():q=add(q,scale(c,ev(linear[i].get(j,0))))
        Q[i]=q
    RQ={}
    for i,q in Q.items():
        for l,c in W[i].items():q=sub(q,Q[l],ev(c))
        RQ[i]=q
    return RQ
