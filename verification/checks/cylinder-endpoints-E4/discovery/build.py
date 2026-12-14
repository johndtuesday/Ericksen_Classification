from pathlib import Path
import sys
from functools import lru_cache
from math import comb
import compute as co
from symbolic import A,S,K,R,model,derivative,necessary
k=S;b=A*A
sn=(b*k+b-2)*(b*k+2*k+3);sd=b*(b*k+2*b-1)*(2*b*k+k-3)
un=b*k+2*k+3;ud=b*k*k*(b*k+2*b-1)
@lru_cache(None)
def power(i,j,n,m):
    return sn**i*sd**(n-i)*un**j*ud**(m-j)
def rational(dic):
    if not dic:return R(0)
    dp=max(i for i,j,l in dic);dq=max(j for i,j,l in dic);terms={}
    for (i,j,l),v in dic.items():terms.setdefault((i,j),{})[0,0,l]=v
    return R(sum((K.from_dict(q)*power(i,j,dp,dq) for (i,j),q in terms.items()),K.constant(0)),sd**dp*ud**dq)
def tay(v):
    n,d=v
    den=rational({e[:2]+(0,):c for e,c in d.terms()})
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
            p=rational(di)/den
            if p:out[m]=p
        ans.append(out)
    assert not ans[0];return ans[1:]
def equations(ix):
    ref=lambda i:i if i<214 else 52+(i-214)//3
    rows=necessary(sorted({ref(i) for i in ix}))
    if max(ix)>=214:ff,_=model()
    return {i:rows[ref(i)] if i<214 else derivative(rows[ref(i)],(i-214)%3,ff) for i in ix}
co.tay=tay;co.necessary=equations;co.vv[2]=-R(k)
