"""Leading equations in the ideal of the moving cylinder with z4=z2=0."""
import json
from pathlib import Path
from symbolic import A,S,U,R,K,LIN,necessary,jets
from derive import add,sub,scale,mul,substitution,basis,solve
one=R(1);zero=R(0)
def enc(c): return [str(c.n),str(c.d)]
def basic(ids,lin=LIN,cuts=(2,4)):
    vals=necessary(sorted(set(ids)|set(lin)))
    raw={i:[{m:c for m,c in j.items() if not set(m).intersection(cuts)} for j in jets(v,4)[:2]] for i,v in vals.items()}
    ls={i:{m[0]:c for m,c in row[0].items()} for i,row in raw.items()}
    tri=basis({i:ls[i] for i in lin})
    for j in sorted(tri,reverse=True):
        r,w=tri[j]
        for l in sorted(tri):
            if l>=j:break
            h,v=tri[l];cf=h.get(j,zero)
            if cf:tri[l]=sub(h,r,cf),sub(v,w,cf)
    free=sorted(set(range(2,17))-set(tri)-set(cuts)); y={i:{(i,):one} for i in free}
    for j,(r,w) in tri.items():y[j]={(k,):-z for k,z in r.items() if k!=j}
    ev=substitution(y);assert all(not ev(rr[0]) for rr in raw.values())
    qu={i:ev(rr[1]) for i,rr in raw.items()};norm={}
    for j,(r,w) in tri.items():
        t={}
        for i,z in w.items():t=sub(t,qu[i],z)
        norm[j]=t
    Q={}
    for i,q in qu.items():
        for j,v in norm.items():q=add(q,scale(v,ls[i].get(j,0)))
        Q[i]=q
    return Q,free,tri
