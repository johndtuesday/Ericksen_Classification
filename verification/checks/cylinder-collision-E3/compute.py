"""Exact local Taylor rows over Q(s,a) on the double-root divisor."""
import json
from functools import lru_cache
from pathlib import Path
from math import comb
from symbolic import K,S,A,R,LIN,necessary
from derive import add,sub,scale,mul,substitution,basis,solve
b=A*A
up=S*(b+1)*(3*S*b*b+S*b-b-3)
down=(S*b+1)*(3*S*b*b-S*b+b-3)
k=R(2*(S*b+1),3*S*b*b+S*b-b-3)
one=R(1);zero=R(0)
free=[2,6,7,9,11,13,15]
vv={2:-k,6:zero,7:1/(2*R(A)),9:zero,11:-1/(2*R(A)),13:zero,15:one}
@lru_cache(None)
def powup(i):return up**i
@lru_cache(None)
def powdown(i):return down**i
def coeff(data,du):
    if not data:return K.constant(0)
    parts={}
    for (i,j,l),c in data.items():parts.setdefault(j,{})[(i,0,l)]=c
    return sum((K.from_dict(p)*powup(j)*powdown(du-j) for j,p in parts.items()),K.constant(0))
def tay(v):
    n,d=v
    den={e[:2]+(0,):c for e,c in d.terms()};denu=max(e[1] for e in den)
    denominator=coeff(den,denu)
    blocks=[{} for _ in range(5)]
    for e,c in n.terms():
        ex=e[2:]
        if ex[4]:continue
        mon=tuple(i for i in range(2,17) if i!=9 for _ in range(ex[i]))
        if len(mon)>4:continue
        for j in range(min(4-len(mon),ex[9])+1):
            m=tuple(sorted(mon+(9,)*j));exp=e[:2]+(ex[0]+ex[9]-j,)
            f=blocks[len(m)].setdefault(m,{})
            f[exp]=f.get(exp,0)+c*comb(ex[9],j)*(-1)**(ex[9]-j)
    ans=[]
    for bloc in blocks:
        out={}
        for m,di in bloc.items():
            du=max(e[1] for e in di)
            p=coeff(di,du)
            if p:out[m]=R(p*powdown(max(denu-du,0)),denominator*powdown(max(du-denu,0)))
        ans.append(out)
    assert not ans[0];return ans[1:]
def evaluate(f,point):
    val=zero
    for m,c in f.items():
        for i in m:c=c*point[i]
        val=val+c
    return val
def normal_data(indices):
    raw={i:tay(v) for i,v in necessary(sorted(set(indices)|set(LIN))).items()}
    print('Taylor rows built',len(raw),flush=True)
    linear={i:{m[0]:c for m,c in data[0].items()} for i,data in raw.items()}
    tri=basis({i:linear[i] for i in LIN})
    for j in sorted(tri,reverse=True):
        r,w=tri[j]
        for l in sorted(tri):
            if l>=j:break
            v,g=tri[l];coe=v.get(j,zero)
            if coe:tri[l]=(sub(v,r,coe),sub(g,w,coe))
    assert sorted(tri)==[3,5,8,10,12,14,16]
    v1={j:{(j,):one} for j in free}
    for j,(r,_) in tri.items():v1[j]={(i,):-c for i,c in r.items() if i!=j}
    ev1=substitution(v1)
    assert all(not ev1(d[0]) for d in raw.values())
    def cn(values):
        out={}
        for j,(_,w) in tri.items():
            v={}
            for i,c in w.items():v=sub(v,values[i],c)
            out[j]=v
        return out
    def correct(values,fixed):
        result={}
        for i,v in values.items():
            for j,r in fixed.items():v=add(v,scale(r,linear[i].get(j,0)))
            result[i]=v
        return result
    qraw={i:ev1(d[1]) for i,d in raw.items()}
    v2=cn(qraw);Q=correct(qraw,v2)
    v2all={i:v2.get(i,{}) for i in v1}
    c3={}
    for i,(_,q,c,_) in raw.items():
        v=ev1(c)
        for (j,l),cf in q.items():
            v=add(v,scale(add(mul(v1[j],v2all[l]),mul(v1[l],v2all[j])),cf))
        c3[i]=v
    v3=cn(c3);C=correct(c3,v3)
    print('Normal graph through cubic order',flush=True)
    # Fourth order evaluated on the surviving projective line after eliminating pivots.
    V={i:[zero,evaluate(v1[i],vv),evaluate(v2all[i],vv),evaluate(v3.get(i,{}),vv)] for i in v1}
    @lru_cache(None)
    def val(m,d):
        if not m:return one if d==0 else zero
        return sum((V[m[0]][j]*val(m[1:],d-j) for j in range(1,min(3,d-len(m)+1)+1)),zero)
    dr={i:sum((co*val(m,4) for block in blocks[1:] for m,co in block.items()),zero) for i,blocks in raw.items()}
    z4={j:sum((-co*dr[i] for i,co in w.items()),zero) for j,(_,w) in tri.items()}
    D={i:v+sum((linear[i].get(j,0)*c for j,c in z4.items()),zero) for i,v in dr.items()}
    for i in LIN:assert not Q[i] and not C[i] and not D[i]
    for i in indices:assert not evaluate(Q[i],vv)
    return {i:(Q[i],C[i],D[i]) for i in indices}
def store(rows,path):
    def pack(f):return [str(f.n),str(f.d)]
    def poly(f):return [[list(k),pack(c)] for k,c in f.items()]
    Path(path).write_text(json.dumps({i:[poly(q),poly(c),pack(d)] for i,(q,c,d) in rows.items()}))
def read(path):
    import flint
    def unpack(c):return R(*(flint.fmpq_mpoly(p,K) for p in c))
    def poly(v):return {tuple(m):unpack(c) for m,c in v}
    return {int(i):(poly(q),poly(c),unpack(d)) for i,(q,c,d) in json.loads(Path(path).read_text()).items()}
