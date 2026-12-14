import sys,json
from pathlib import Path

import flint,attachment
from functools import lru_cache
from itertools import combinations_with_replacement as comb
from symbolic import K
P=1009
def fourth(s,U,mix):
    degree=4;attachment.P=P;pol,_,_=attachment.system(s,U)
    ix=[j for j in range(2,17) if j!=4]
    R=flint.nmod_mpoly_ctx.get(['z'+str(i) for i in ix],P)
    z=R.gens();subs=[R.constant(0) for j in range(17)]
    subs[0]=R.constant(mix);subs[1]=R.constant(1);subs[9]=R.constant(-mix%P)
    for j,v in zip(ix,z):subs[j]+=v
    rows=[{tuple(e):int(c) for e,c in g.compose(*subs,ctx=R).to_dict().items() if sum(e)<=4} for g in pol]
    m=len(ix); unit=lambda i:tuple(int(j==i) for j in range(m))
    L=flint.nmod_mat([[r.get(unit(j),0) for j in range(m)] for r in rows],P)
    sel=[3,5,8,10,12,14,16];indices=[0,7,18,40,44,52,79];selected=[ix.index(j) for j in sel]; free=[j for j in range(m) if j not in selected]
    A=flint.nmod_mat([[L[i,j] for j in selected] for i in indices],P)
    inv=A.inv();tiny=flint.nmod_mpoly_ctx.get(['v'+str(ix[j]) for j in free],P);T=tiny.gens();O=tiny.constant(0)
    V=[O for j in ix]
    for j,v in zip(free,T):V[j]=v
    # Homogeneous substitution evaluated by degree avoids large intermediate powers.
    def subblocks(slots, deg):
        mono=[{} for _ in range(m)]
        for i,value in enumerate(slots):
            split=[{} for _ in range(deg+1)]
            for ex,c in value.to_dict().items():
                if sum(ex)<=deg: split[sum(ex)][ex]=c
            mono[i]=[tiny.from_dict(q) for q in split]
        @lru_cache(None)
        def mon(ex,k):
            if not ex:return tiny.constant(int(k==0))
            if len(ex)>k:return O
            return sum((mono[ex[0]][a]*mon(ex[1:],k-a) for a in range(1,k-len(ex)+2)),O)
        return mon
    rs=[[(tuple(i for i,v in enumerate(e) for _ in range(v)),c) for e,c in r.items()] for r in rows]
    def order(row,mon,k):
        return sum((c*mon(e,k) for e,c in row if len(e)<=k),O)
    for k in range(1,degree+1):
        mon=subblocks(V,k); resid=[order(rs[i],mon,k) for i in indices]
        for t,j in enumerate(selected):V[j]-=sum((int(inv[t,b])*v for b,v in enumerate(resid)),O)
    mon=subblocks(V,degree)
    allrows=[[order(row,mon,k) for k in range(2,degree+1)] for row in rs]
    for i in indices: assert not any(allrows[i])

    data=json.loads(Path('forms.json').read_text());n,d=[flint.fmpq_mpoly(v,K)(s,U,mix) for v in data['forms']['k']]
    k=int(n.p)*int(d.q)*pow(int(n.q)*int(d.p),-1,P)%P
    vv=[-k%P,0,pow(2*mix,-1,P),0,-pow(2*mix,-1,P)%P,0,1]
    zero=(0,)*len(vv);ms=[t for o in (2,3) for t in comb(range(7),o)];by={t:j for j,t in enumerate(ms)}
    qq=[];cc=[];qq4=[]
    def code(pol):return {by[tuple(j for j,t in enumerate(e) for _ in range(t))]:int(c) for e,c in pol.to_dict().items()}
    for q,c,d in allrows:
        assert int(q(*vv))==0
        qq.append(code(q));cc.append(code(c));qq4.append(int(d(*vv)))
    def scaled(r,k):return {j:v*k%P for j,v in r.items() if v*k%P}
    def sub(r,w,k):
        for j,v in w.items():
            n=(r.get(j,0)-k*v)%P
            if n:r[j]=n
            elif j in r:del r[j]
    inputs=[(q|c ,v,('row',i)) for i,(q,c,v) in enumerate(zip(qq,cc,qq4))]
    # Include the linear multiples of the independent quadratic rows first or last.
    ids=[1,3,10,13,21,24,32,35,41,51,53,54,55,80,113,178]
    mult=[({by[tuple(sorted(ms[j]+(l,)))]:b for j,b in qq[i].items()},vv[l]*int(allrows[i][1](*vv))%P,(i,l)) for i in ids for l in range(7)]
    for name,inp in [('constant',inputs),('mult first',mult+inputs),('mult last',inputs+mult)]:
        cand=[];bs={}
        for r,val,tag in inp:
            rr=r.copy();v=val;w={tag:1}
            for j,(g,d,p) in sorted(bs.items()):
                c=rr.get(j,0)
                if c:sub(rr,g,c);sub(w,p,c);v=(v-c*d)%P
            if rr:
                j=min(rr);iv=pow(rr[j],-1,P);bs[j]=(scaled(rr,iv),v*iv%P,scaled(w,iv))
            elif v:cand.append((len(w),tag,v,list(w)))
        if name=='mult first': assert len(cand)==35 and len(bs)==93
        print('sample',s,U,mix,'k',k,name,'basis',len(bs),'nonzero quartics',len(cand), 'shortest support',min(c[0] for c in cand) if cand else None,flush=True)
if __name__=='__main__':
    fourth(4,7,430)
    fourth(4,9,196)
    for u,a in [(7,430),(9,196)]:
        counts,_=attachment.test(4,u,a,4)
        assert counts==[1,7,10,4,0]
