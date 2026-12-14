"""Test every 0--3 jet in the 214-row ambient system with only the mixing parameter fixed."""
import time,json
from functools import lru_cache
from pathlib import Path
import flint
from symbolic import necessary,jets,LIN,QUAD,R,K,A,S,U
from derive import add,sub,scale,mul,substitution,basis
owners=sorted(set(QUAD+[56,90]))
def audit():
    raw={i:jets(v,None) for i,v in necessary(range(214)).items()}
    print('All 214 ambient Taylor expansions ready',flush=True)
    lin={i:{m[0]:v for m,v in row[0].items()} for i,row in raw.items()}
    tri=basis({i:lin[i] for i in LIN})
    for j in sorted(tri,reverse=True):
        r,b=tri[j]
        for i in sorted(tri):
            if i>=j:break
            v,w=tri[i];c=v.get(j)
            if c:tri[i]=(sub(v,r,c),sub(w,b,c))
    ix=range(2,17);free=sorted(set(ix)-set(tri))
    one=R(1);a=R(A);M=R(U-1,S-U)
    v1={i:{(i,):one} for i in free}
    for j,(r,_) in tri.items():v1[j]={(i,):-c for i,c in r.items() if i!=j}
    ev=substitution(v1);assert all(not ev(l) for l,_,_ in raw.values())
    print('all linear terms verified',flush=True)
    def corr(terms):
        cn={j:{} for j in tri}
        for j,(_,w) in tri.items():
            for i,c in w.items():cn[j]=sub(cn[j],terms[i],c)
        rr={}
        for i,v in terms.items():
            for j in tri:v=add(v,scale(cn[j],lin[i].get(j,0)))
            rr[i]=v
        return cn,rr
    n2,qs=corr({i:ev(q) for i,(_,q,_) in raw.items()})
    graph={i:{} for i in free}
    wg={(7,):one};yg={(6,):one};tg={(15,):one};xg={(2,):one}
    t=add(sub(tg,wg,a),yg)
    graph.update({2:xg,4:scale(wg,-1/a),6:yg,7:add(wg,scale(t,1/(2*a))),11:scale(t,-1/(2*a)),15:t})
    pg=substitution(graph)
    v1p={j:pg(v) for j,v in v1.items()};v2p={j:pg(n2[j]) if j in tri else {} for j in ix}
    prv=substitution(v1p)
    data=json.loads(Path('forms.json').read_text())['forms']
    B,C,k=[R(*[flint.fmpq_mpoly(p,K) for p in data[key]]) for key in ('B','C','k')]
    @lru_cache(None)
    def normal(mon):
        y=mon.count(6);x=mon.count(2)
        if y>=2:
            v=list(mon);v.remove(6);v.remove(6);return scale(normal(tuple(sorted(v+[7,7]))),M)
        if x>=2:
            v=list(mon);v.remove(2);v.remove(2)
            return add(scale(normal(tuple(sorted(v+[2,15]))),-B),scale(normal(tuple(sorted(v+[15,15]))),-C))
        if x and mon.count(15)>=2:
            assert len(mon)==3;return {(15,15,15):-k}
        return {mon:one}
    def nf(v):
        w={}
        for m,c in v.items():w=add(w,scale(normal(m),c))
        return w
    assert all(not nf(pg(q)) for q in qs.values())
    print('all restricted quadratics verified',flush=True)
    cp={}
    for i,(_,q,c) in raw.items():
        p=prv(c)
        for (j,l),b in q.items():p=add(p,scale(add(mul(v1p[j],v2p[l]),mul(v1p[l],v2p[j])),b))
        cp[i]=nf(p)
    _,cs=corr(cp)
    print('cubic normal values reconstructed',flush=True)
    bs=basis({i:qs[i] for i in owners})
    print('full-space quadratic rank at least',len(bs),flush=True)
    paired={}
    for j,(q,w) in bs.items():
        v={}
        for i,c in w.items():v=add(v,scale(cs[i],c))
        paired[j]=(q,v)
    # Evaluate prospective functionals on each actual row. All equations must use one common linear map.
    keys=sorted(paired);dual={}
    for j in reversed(keys):
        q,c=paired[j]
        for l in keys:
            if l>j and l in q:c=sub(c,dual[l],q[l])
        dual[j]=c
    used={};other={}
    for j in reversed(keys):
        q,_=paired[j];v={l:c for l,c in q.items() if l not in paired}
        for l in keys:
            if l>j and l in q:v=sub(v,other[l],q[l])
        other[j]=v
    factors=set()
    for dic in [dual,other]:
        for v in dic.values():
            for c in v.values():
                for f,e in c.d.factor()[1]:factors.add(str(f/f.leading_coefficient()))
    for i in raw:
        v=cs[i];q={m:c for m,c in qs[i].items() if m not in paired}
        for j in keys:
            c=qs[i].get(j,0)
            if c:v=sub(v,dual[j],c);q=sub(q,other[j],c)
        if q or v:
            print('residual',i,'q',list(q),'v',list(v),flush=True);raise ValueError('surviving row')
    print('All 214 paired row identities verified. Rank',len(keys),flush=True)
    Path('dual_denominators.json').write_text(json.dumps(sorted(factors),indent=2))
if __name__=='__main__':audit()
