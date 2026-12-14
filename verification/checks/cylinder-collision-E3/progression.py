"""Taylor equations at the shared cylinder of a geometric progression."""
from compute import *
from symbolic import derivative,model
# At this parameter s=a^-4, u=-a^-2 and the extra section is z4=0.
def taylor(f,degree):
    n,d=f;terms=[{} for _ in range(degree+1)]
    for ex,c in n.terms():
        i,j,*e=ex
        if e[4]:continue
        m=tuple(l for l in range(2,17) if l!=9 for _ in range(e[l]))
        if len(m)>degree:continue
        for h in range(min(e[9],degree-len(m))+1):
            mon=tuple(sorted(m+(9,)*h));k=-4*i-2*j+e[0]+e[9]-h
            t=terms[len(mon)].setdefault(mon,{})
            t[k]=t.get(k,0)+c*(-1)**((j+e[9]-h)%2)*comb(e[9],h)
    dd={}
    for ex,c in d.terms():
        i,j=ex[:2];k=-4*i-2*j;dd[k]=dd.get(k,0)+c*(-1)**(j%2)
    def conv(q):
        q={i:v for i,v in q.items() if v}
        if not q:return zero
        k=min(q);n=K.from_dict({(0,0,i-k):v for i,v in q.items()})
        return R(n*A**max(k,0),A**max(-k,0))
    den=conv(dd);assert den
    out=[]
    for g in terms:
        v={m:conv(v)/den for m,v in g.items()};out.append({m:c for m,c in v.items() if c})
    assert not out[0];return out[1:]
def equations(ids,degree=3):
    ref=lambda i:i if i<214 else 52+(i-214)//3
    rows=necessary(sorted({ref(i) for i in ids}))
    if max(ids)>=214:ff,_=model()
    return {i:taylor(rows[ref(i)] if i<214 else derivative(rows[ref(i)],(i-214)%3,ff),degree) for i in ids}
def progression_rows(indices):
    ids=sorted(set([0,7,18,40,52,55,79])|set(indices))
    raw=equations(ids,4);lin=[0,7,18,40,52,55,79];linear={i:{m[0]:c for m,c in v[0].items()} for i,v in raw.items()}
    tri=basis({i:linear[i] for i in lin})
    for j in sorted(tri,reverse=True):
        q,w=tri[j]
        for l in sorted(tri):
            if l>=j:break
            v,g=tri[l];c=v.get(j,0)
            if c:tri[l]=sub(v,q,c),sub(g,w,c)
    print('graph',list(tri),flush=True)
    v1={i:{(i,):one} for i in free}
    for j,(r,w) in tri.items():v1[j]={(i,):-c for i,c in r.items() if j!=i}
    ev=substitution(v1);assert all(not ev(z[0]) for z in raw.values())
    def correct(h):
        n2={j:{} for j in tri}
        for j,(_,w) in tri.items():
            for i,c in w.items():n2[j]=sub(n2[j],h[i],c)
        Q={}
        for i,v in h.items():
            for j in tri:v=add(v,scale(n2[j],linear[i].get(j,0)))
            Q[i]=v
        return n2,Q
    n2,Q=correct({i:ev(z[1]) for i,z in raw.items()});cs={}
    for i,(l,q,c,d) in raw.items():
        v=ev(c)
        for (j,k),z in q.items():v=add(v,scale(add(mul(v1[j],n2.get(k,{})),mul(v1[k],n2.get(j,{}))),z))
        cs[i]=v
    n3,C=correct(cs)
    def veval(x):
        v0={2:R(x),6:zero,7:one/(2*R(A)),9:zero,11:-one/(2*R(A)),13:zero,15:one}
        V={j:[zero,evaluate(v1[j],v0),evaluate(n2.get(j,{}),v0),evaluate(n3.get(j,{}),v0)] for j in v1}
        @lru_cache(None)
        def mon(m,d):
            if not m:return one if d==0 else zero
            return sum((V[m[0]][j]*mon(m[1:],d-j) for j in range(1,min(3,d-len(m)+1)+1)),zero)
        rr={i:sum((c*mon(m,4) for block in terms[1:] for m,c in block.items()),zero) for i,terms in raw.items()}
        normal={j:sum((-c*rr[i] for i,c in w.items()),zero) for j,(_,w) in tri.items()}
        return {i:f+sum((linear[i].get(j,0)*v for j,v in normal.items()),zero) for i,f in rr.items()}
    vals=[veval(j) for j in range(5)]
    fac=set()
    for f,w in tri.values():
        for c in w.values():fac.update(str(p/p.leading_coefficient()) for p,m in c.d.factor()[1])
    return [{i:(Q[i],C[i],v[i]) for i in ids} for v in vals], sorted(fac)
