"""Exact cylinder normal-cone calculation along the entire parameter line.
Units used by row reduction are recorded by irreducible numerator factors.
"""
import argparse
from itertools import combinations_with_replacement
from collections import defaultdict
from functools import lru_cache
from math import comb
from pathlib import Path
import json, flint
from emit import rows

def add(v,w):
    d=v.copy()
    for m,c in w.items():
        n=d.get(m,0)+c
        if n:d[m]=n
        elif m in d:del d[m]
    return d
def scale(v,c):return {k:b*c for k,b in v.items() if c and b}
def sub(v,w,c):
    if not c:return v
    return add(v,scale(w,-c))
def mul(v,w):
    d={}
    for k,c in v.items():
        for l,b in w.items():
            m=tuple(sorted(k+l)); d[m]=d.get(m,0)+c*b
    return {m:c for m,c in d.items() if c}
def subst(v,slots):
    @lru_cache(None)
    def mon(m):
        if len(m)==1:return slots[m[0]]
        return mul(mon(m[:-1]),slots[m[-1]])
    d={}
    for m,c in v.items():d=add(d,scale(mon(m),c))
    return d

class Fr:
    __slots__=('n','d')
    def __init__(self,n,d=None):
        if isinstance(n,Fr):self.n,self.d=n.n,n.d;return
        n=n if isinstance(n,PT) else pp([n])
        if d is None or d==ONE or not n:
            self.n,self.d=n,ONE
        else:
            g=n.gcd(d); n=n//g;d=d//g
            lc=d.leading_coefficient()
            self.n,self.d=n/lc,d/lc
    def __bool__(self):return bool(self.n)
    def __neg__(self):return Fr(-self.n,self.d)
    def __add__(x,y):
        if not y:return x
        if not x:return y
        if not isinstance(y,Fr):y=Fr(y)
        if x.d==y.d:return Fr(x.n+y.n,x.d)
        return Fr(x.n*y.d+y.n*x.d,x.d*y.d)
    __radd__=__add__
    def __sub__(x,y):return x+(-y)
    def __rsub__(x,y):return (-x)+y
    def __mul__(x,y):
        if not isinstance(y,Fr):y=Fr(y)
        return Fr(x.n*y.n,x.d*y.d)
    __rmul__=__mul__
    def __truediv__(x,y):
        if not isinstance(y,Fr):y=Fr(y)
        if not y:raise ZeroDivisionError
        return Fr(x.n*y.d,x.d*y.n)
    def __rtruediv__(x,y):return Fr(y)/x
    def __pow__(x,n):return Fr(x.n**n,x.d**n)
    def __repr__(x):return str(x.n) if x.d==ONE else '('+str(x.n)+')/('+str(x.d)+')'

def init(p):
    global PT,pp,ONE
    PT=flint.nmod_poly if p else flint.fmpq_poly
    pp=(lambda v:PT(v,p)) if p else PT;ONE=pp([1])
def mark(c):
    if isinstance(c,Fr):
        if c.n.degree()>0:
            for f,_ in c.n.factor()[1]:
                if str(f) not in bad:
                    bad[str(f)]=[str(x) for x in f.coeffs()]
    return c
def gauss(rows,companion=None):
    basis={}; owners=[]
    for i,r in enumerate(rows):
        rr=r.copy(); cc=companion[i].copy() if companion is not None else {}
        for j,(b,k) in sorted(basis.items()):
            coeff=rr.get(j,0)
            if coeff:rr=sub(rr,b,coeff);cc=sub(cc,k,coeff)
        if rr:
            j=min(rr); inv=1/mark(rr[j]);basis[j]=(scale(rr,inv),scale(cc,inv));owners.append(i)
        elif cc:yield None,cc,i
    yield basis,owners,None
def red(r,b):
    for j,(q,_) in sorted(b.items()):
        if r.get(j):r=sub(r,q,r[j])
    return r

def make_raw(s,u,p,cut):
    raw=[]
    for poly in rows(s,u,p):
        jets=[defaultdict(dict) for _ in range(4)]
        for e,c in poly.to_dict().items():
            if cut is not None and e[cut]:continue
            mon=tuple(i for i in range(2,17) if i!=9 for _ in range(e[i]))
            if len(mon)>3:continue
            for k in range(min(3-len(mon),e[9])+1):
                m=tuple(sorted(mon+(9,)*k)); j=e[0]+e[9]-k
                d=jets[len(m)][m]; z=int(c) if p else c
                d[j]=d.get(j,0)+(-1)**(e[9]-k)*comb(e[9],k)*z
        row=[]
        for jet in jets:
            item={}
            for m,d in jet.items():
                f=pp([d.get(j,0) for j in range(max(d)+1)])
                if f:item[m]=f
            row.append(item)
        assert not row[0]
        raw.append(row[1:])
    return raw

def calc(raw,a,num,cut,full=False,report=None):
    jets=[[{m:n for m,x in part.items() if (n:=num(x))} for part in row] for row in raw]
    ix=[i for i in range(2,17) if i!=cut]
    # Select pivot coordinates from left to right, keep each equation in its original ambient order.
    linear=[{m[0]:v for m,v in L.items()} for L,_,_ in jets]
    _,sel,_=list(gauss(linear))[-1];tri={}
    for i in sel:
        r=linear[i].copy(); w={i:num(ONE)}
        for j,(q,p) in sorted(tri.items()):
            c=r.get(j,0)
            if c:r=sub(r,q,c);w=sub(w,p,c)
        j=min(r); iv=1/mark(r[j]);tri[j]=(scale(r,iv),scale(w,iv))
    for j in sorted(tri,reverse=True):
        q,p=tri[j]
        for k in sorted(tri):
            if k>=j:break
            v,w=tri[k];c=v.get(j,0)
            if c:tri[k]=(sub(v,q,c),sub(w,p,c))
    free=sorted(set(ix)-set(tri))
    print('linear pivots',sorted(tri),'rows',sel,'free',free,flush=True)
    slots={j:{(j,):num(ONE)} for j in free}
    for j,(q,_) in tri.items():slots[j]={(k,):-v for k,v in q.items() if k!=j}
    H=[subst(Q,slots) for _,Q,_ in jets]
    h2={j:{} for j in ix}
    for j,(_,w) in tri.items():
        for k,c in w.items():h2[j]=sub(h2[j],H[k],c)
    Qs=[]
    for h,l in zip(H,linear):
        for j in tri:h=add(h,scale(h2[j],l.get(j,0)))
        Qs.append(h)
    if __import__('os').environ.get('TRACE_RANK'):
        qq,ij,_=list(gauss(Qs))[-1];print('Q owners',ij)
        print('normal graph',slots)
    if full:return jets,linear,slots,h2,tri,Qs,free
    if free!=[2,6,7,9,11,13,15] or not a:return False
    one=num(ONE)
    twoa=mark(2*a)
    forms=[{(6,):one},{(9,):one},{(13,):one},{(11,):one,(15,):one/twoa},{(7,):one,(11,):one}]
    planes={i:{(i,):one} for i in free}
    for form in forms:
        b,_,_=list(gauss([subst(q,planes) for q in Qs]))[-1]
        f=subst(form,planes)
        if red(mul(f,f),b):return False
        j=min(f)[0]
        v={(k[0],):-c/mark(f[(j,)]) for k,c in f.items() if k!=(j,)}
        # Compose the preceding parametrization with this linear solution.
        m={k:{(k,):one} for k in free};m[j]=v
        planes={k:subst(v,m) if v else {} for k,v in planes.items()}
    qb=[subst(q,planes) for q in Qs]
    assert all(set(m).issubset({2,15}) for q in qb for m in q)
    y={i:subst(v,planes) for i,v in slots.items()}
    y2={i:subst(v,planes) for i,v in h2.items()}
    cubes=[]
    for _,Q,C in jets:
        c=subst(C,y)
        for (i,j),v in Q.items():c=add(c,scale(add(mul(y[i],y2[j]),mul(y2[i],y[j])),v))
        cubes.append(c)
    corr={j:{} for j in tri}
    for j,(_,w) in tri.items():
        for k,c in w.items():corr[j]=sub(corr[j],cubes[k],c)
    actual=[]
    for c,l in zip(cubes,linear):
        for j in tri:c=add(c,scale(corr[j],l.get(j,0)))
        actual.append(c)
    # Only combinations whose quadratics cancel identically on the whole tangent space can contribute cubics.
    source=[(v,i) for b,v,i in gauss(Qs,actual) if b is None];cur=[v for v,i in source]
    br,ind,_=list(gauss(qb))[-1]
    bs=list(b[0] for b in br.values())
    for q in bs:
        for j in (2,15):cur.append(mul(q,{(j,):one}))
    bc,_,_=list(gauss(cur))[-1]
    if report is not None or __import__('os').environ.get('BINARY_FORMS'):
        # Conic times the two coordinates accounts for two of the cubic directions.
        qc=list(gauss([mul(q,{(j,):one}) for q in bs for j in (2,15)]))[-1][0]
        linear_remainders=[red(q,qc) for q in cur]
        rb,idx,_=list(gauss(linear_remainders))[-1]
        print('cubic residual row',[(i,source[i][1]) for i in idx if i<len(source)])
        if report is not None:report.update(conic=bs[0],cubic=list(v for v,_ in rb.values())[0])
        print('binary conic',bs)
        print('additional cubic',[v for v,_ in rb.values()])
    print('binary quadratic rank',len(br),'binary cubic rank',len(bc),flush=True)
    for d in (4,5):
        hh=[mul(q,{(j,):one}) for q,_ in bc.values() for j in (2,15)]
        bc,_,_=list(gauss(hh))[-1]
        print('binary degree',d,'rank',len(bc),flush=True)
        if len(bc)==d+1:return True
    print('quadratic',str(bs)[:1800],flush=True)
    return False

if __name__=='__main__':
    cli=argparse.ArgumentParser()
    for arg,default in [('s',4),('u',7),('p',101),('cut',4)]: cli.add_argument('--'+arg,type=int,default=default)
    cli.add_argument('--out',default='bad.json')
    args=cli.parse_args();init(args.p);bad={};raw=make_raw(args.s,args.u,args.p,args.cut)
    ans=calc(raw,Fr(pp([0,1])),Fr,args.cut)
    print('generic proved',ans,'exceptional factors',bad,flush=True)
    Path(args.out).write_text(json.dumps(bad,indent=2))
