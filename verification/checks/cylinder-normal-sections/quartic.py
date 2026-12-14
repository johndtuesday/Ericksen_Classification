"""Full fourth-order local Macaulay test, including nonrational residue-field points."""
from functools import lru_cache
from itertools import combinations_with_replacement as combinations
import flint
import local
from local import add,sub,scale,mul,gauss
from emit import rows
from math import comb

def test(s,u,p,field,a,El,plane=0,more=False):
    d=field.degree(); one=El(1); zero=El(0)
    if more:
        import attachment
        attachment.P=p;raw,der,extra=attachment.system(s,u)
        raw=raw+[der(g,i) for g in extra for i in range(3)]
    else:raw=rows(s,u,p)
    ix=list(range(2,17)); A=[one]
    for _ in range(10):A.append(A[-1]*a)
    jets=[]
    for poly in raw:
        rr=[{} for _ in range(5)]
        for ex,c in poly.to_dict().items():
            m=tuple(i for i in ix if i!=9 for _ in range(ex[i]))
            if len(m)>4:continue
            for k in range(min(ex[9],4-len(m))+1):
                mon=tuple(sorted(m+(9,)*k));o=len(mon)
                v=int(c)*(-1)**(ex[9]-k)*comb(ex[9],k)
                rr[o][mon]=rr[o].get(mon,zero)+v*A[ex[0]+ex[9]-k]
        assert not any(rr[0].values())
        jets.append([{m:v for m,v in r.items() if v} for r in rr])
    import random
    rnd=random.Random(76109+plane)
    cuts=[rnd.randrange(p) if plane else (3*j*j+5*j+7)%p for j in ix]
    print('linear section',plane,'second layer',more,flush=True)
    jets.append([{}, {(j,):El(c) for j,c in zip(ix,cuts) if c},{},{},{}])
    linear=[{m[0]:v for m,v in row[1].items()} for row in jets]
    tri={}
    for i,r in enumerate(linear):
        rr=r.copy();w={i:one}
        for k,(q,b) in sorted(tri.items()):
            c=rr.get(k,zero)
            if c:rr=sub(rr,q,c);w=sub(w,b,c)
        if rr:
            k=min(rr);iv=1/rr[k];tri[k]=(scale(rr,iv),scale(w,iv))
    for k in sorted(tri,reverse=True):
        q,b=tri[k]
        for j in sorted(tri):
            if j>=k:break
            r,w=tri[j];c=r.get(k,zero)
            if c:tri[j]=(sub(r,q,c),sub(w,b,c))
    free=sorted(set(ix)-set(tri)); ns=len(free)
    ctx=flint.nmod_mpoly_ctx.get(['v'+str(i) for i in free]+['alpha'],p)
    zz=ctx.gens(); z=zz[-1];O=ctx.constant(0);unit=ctx.constant(1)
    mod=sum((int(c)*z**j for j,c in enumerate(field.modulus().coeffs())),O)
    def norm(x):return x%mod
    cache={}
    def pol(c):
        key=tuple(map(int,c.v.to_list()))
        if key not in cache:cache[key]=sum((v*z**k for k,v in enumerate(key)),O)
        return cache[key]
    jr=[[(m,pol(c)) for part in r[1:] for m,c in part.items()] for r in jets]
    subvec={i:[O]*5 for i in ix}
    for j,v in zip(free,zz):subvec[j][1]=v
    def evaluator():
        @lru_cache(None)
        def mon(m,k):
            if not m:return unit if k==0 else O
            if len(m)>k:return O
            return norm(sum((subvec[m[0]][n]*mon(m[1:],k-n) for n in range(1,k-len(m)+2)),O))
        return lambda row,k:norm(sum((v*mon(m,k) for m,v in row if len(m)<=k),O))
    for k in range(1,5):
        ev=evaluator();inds={i for _,w in tri.values() for i in w}
        vals={i:ev(jr[i],k) for i in inds}
        for t,(_,w) in tri.items():subvec[t][k]=-norm(sum((pol(c)*vals[i] for i,c in w.items()),O))
    ev=evaluator()
    mons=[m for k in range(2,5) for m in combinations(range(ns),k)]
    indices={m:i for i,m in enumerate(mons)}
    def convert(poly):
        di={}
        for ex,co in poly.to_dict().items():
            m=tuple(j for j in range(ns) for _ in range(ex[j])); idx=indices[m]
            if idx not in di:di[idx]=[0]*d
            di[idx][ex[-1]]=int(co)
        return {k:field(v) for k,v in di.items()}
    initial=[convert(sum((ev(r,k) for k in (2,3,4)),O)) for r in jr]
    bases=[field.gen()**j for j in range(d)]; cl={}
    def echelon(vs):
        vs=[v for v in vs if v]; nc=len(mons)
        mat=flint.nmod_mat(len(vs)*d,nc*d,p)
        for i,r in enumerate(vs):
            for j,c in r.items():
                key=tuple(map(int,c.to_list()))
                if key not in cl:cl[key]=[[(t,int(w)) for t,w in enumerate((c*b).to_list()) if w] for b in bases]
                for n,data in enumerate(cl[key]):
                    for t,w in data:mat[d*i+n,d*j+t]=w
        R,rank=mat.rref();assert rank%d==0
        result=[]
        for i in range(0,rank,d):
            row={}
            for j in range(nc):
                coeff=[int(R[i,j*d+n]) for n in range(d)]
                if any(coeff):row[j]=field(coeff)
            pivot=min(row)
            assert row[pivot]==1
            result.append(row)
        return result
    rr=echelon(initial)
    for _ in range(2):
        ext=[{indices[tuple(sorted(mons[j]+(v,)))]:c for j,c in r.items() if len(mons[j])<4} for r in rr for v in range(ns)]
        rr=echelon(rr+ext)
    heads={min(r) for r in rr}
    counts=[1,ns]+[sum(j not in heads and len(m)==k for j,m in enumerate(mons)) for k in (2,3,4)]
    print('full quartic Hilbert counts',counts,flush=True)
    if counts[-1]==0:return True
    if counts[-1]==1:
        # A nonzero direction evaluates quartics by a fourth power, with all
        # 2-by-2 minors of the (1,3) monomial flattening zero.
        last=next(j for j,m in enumerate(mons) if len(m)==4 and j not in heads)
        ell={mons[last]:field(1)}
        for r in rr:
            h=min(r)
            if len(mons[h])==4:ell[mons[h]]=-r.get(last,field(0))
        cols=list(combinations(range(ns),3))
        arr=[[ell.get(tuple(sorted((i,)+m)),field(0)) for m in cols] for i in range(ns)]
        i0,j0=next((i,j) for i,row in enumerate(arr) for j,v in enumerate(row) if v!=0)
        for i,row in enumerate(arr):
            for j,v in enumerate(row):
                det=arr[i0][j0]*v-arr[i][j0]*arr[i0][j]
                if det!=0:
                    print('fourth-power minor',i0,j0,i,j,det,flush=True);return True
    if 1<counts[-1]<=8:
        last=[j for j,m in enumerate(mons) if len(m)==4 and j not in heads]
        ell={mons[j]:{(k,):one} for k,j in enumerate(last)}
        for row in rr:
            h=min(row)
            if len(mons[h])==4:ell[mons[h]]={(k,):El(-row[j]) for k,j in enumerate(last) if j in row}
        cs=list(combinations(range(ns),3))
        arr=[[ell.get(tuple(sorted((j,)+m)),{}) for m in cs] for j in range(ns)]
        target=len(last)*(len(last)+1)//2;bas={}
        def insert(r):
            for k,(b,_) in sorted(bas.items()):
                if r.get(k):r=sub(r,b,r[k])
            if r:
                k=min(r);bas[k]=(scale(r,1/r[k]),{})
        for i in range(ns):
            for j in range(i+1,ns):
                for l in range(len(cs)):
                    for m in range(l+1,len(cs)):
                        if (arr[i][l] and arr[j][m]) or (arr[i][m] and arr[j][l]):
                            insert(sub(mul(arr[i][l],arr[j][m]),mul(arr[i][m],arr[j][l]),one))
                            if len(bas)==target:
                                print('fourth-power minor quadrics span',target,flush=True);return True
        for k in (3,4,5):
            forms=[mul(v,{(j,):one}) for v,_ in bas.values() for j in range(len(last))]
            bas=list(gauss(forms))[-1][0]
            if len(bas)==comb(k+len(last)-1,k):
                print('fourth-power minors fill degree',k,flush=True);return True
    return False
