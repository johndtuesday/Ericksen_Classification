"""Characteristic-zero cylinder normal graph, quadratic plane and cubic compatibility."""
from symbolic import necessary,jets,LIN,R,K,A
from functools import lru_cache
import json
from pathlib import Path
def add(r,w):
    v=r.copy()
    for k,c in w.items():
        n=v.get(k,0)+c
        if n:v[k]=n
        elif k in v:del v[k]
    return v
def scale(v,c):return {k:b*c for k,b in v.items() if c and b}
def sub(v,w,c):return add(v,scale(w,-c)) if c else v
def mul(v,w):
    r={}
    for i,b in v.items():
        for j,c in w.items():
            k=tuple(sorted(i+j));r[k]=r.get(k,0)+b*c
    return {k:b for k,b in r.items() if b}
def substitution(slots):
    @lru_cache(None)
    def mon(m):
        return slots[m[0]] if len(m)==1 else mul(mon(m[:-1]),slots[m[-1]])
    def use(v):
        r={}
        for m,c in v.items():r=add(r,scale(mon(m),c))
        return r
    return use
def basis(rows):
    b={}
    for i,rr in rows.items():
        r=rr.copy();w={i:R(1)}
        for j,(v,c) in sorted(b.items()):
            k=r.get(j,0)
            if k:r=sub(r,v,k);w=sub(w,c,k)
        if r:
            j=min(r);iv=1/r[j];b[j]=(scale(r,iv),scale(w,iv))
    return b
def solve(b,goal):
    r=goal.copy();w={}
    for j,(v,c) in sorted(b.items()):
        k=r.get(j,0)
        if k:r=sub(r,v,k);w=add(w,scale(c,k))
    if r:raise ValueError('No exact row identity '+str(list(r)))
    return w
SQ=[[156],[1,3,10,13,21,24,51,55,178],[28,41,76,109,110],[1,3,10,51],[41]]
SY=[32,35,53,80,113]
class Proof:
    def __init__(self,raw):
        self.fac={};self.raw=raw
    def note(self,key,co):
        fac=self.fac.setdefault(key,set())
        for c in co:
            if isinstance(c,R):
                for p,_ in c.d.factor()[1]:
                    fac.add(str(p/p.leading_coefficient()))
    def run(self):
        ids=self.raw;raw=self.raw;ix=[i for i in range(2,17) if i!=4]
        linear={i:{m[0]:c for m,c in L.items()} for i,(L,_,_) in raw.items()}
        tri=basis({i:linear[i] for i in LIN})
        for j in sorted(tri,reverse=True):
            q,c=tri[j]
            for k in sorted(tri):
                if k>=j:break
                v,w=tri[k];t=v.get(j,0)
                if t:tri[k]=(sub(v,q,t),sub(w,c,t))
        free=sorted(set(ix)-set(tri));assert free==[2,6,7,9,11,13,15]
        v1={j:{(j,):R(1)} for j in free}
        for j,(q,c) in tri.items():
            v1[j]={(k,):-t for k,t in q.items() if k!=j}
            self.note('linear_inverse',c.values())
        print('linear graph',v1,flush=True)
        vf=substitution(v1)
        assert all(not vf(L) for L,_,_ in raw.values())
        h={i:vf(Q) for i,(_,Q,_) in raw.items()}
        v2={j:{} for j in ix}
        for j,(_,w) in tri.items():
            for i,c in w.items():v2[j]=sub(v2[j],h[i],c)
        def correct(input):
            corr={j:{} for j in tri}
            for j,(_,w) in tri.items():
                for k,c in w.items():corr[j]=sub(corr[j],input[k],c)
            out={}
            for i,r in input.items():
                for j in tri:r=add(r,scale(corr[j],linear[i].get(j,0)))
                out[i]=r
            return out
        qs=correct(h);self.qs=qs
        a=R(A);one=R(1)
        forms=[{(13,):one},{(9,):one},{(6,):one},{(11,):one,(15,):1/(2*a)},{(7,):one,(11,):one}]
        plane={j:{(j,):one} for j in free}
        for n,(f,idx) in enumerate(zip(forms,SQ)):
            sc=substitution(plane);g=sc(f); q={i:sc(qs[i]) for i in idx}
            coeff=solve(basis(q),mul(g,g))
            chk=mul(g,g)
            for i,c in coeff.items():chk=sub(chk,q[i],c)
            assert not chk
            self.note('square'+str(n+1),coeff.values())
            print('verified square',n+1,'support',list(coeff),flush=True)
            j=min(g)[0]
            sl={i:{(i,):one} for i in free}
            sl[j]={(k[0],):-c/g[(j,)] for k,c in g.items() if k!=(j,)}
            use=substitution(sl);plane={j:use(v) for j,v in plane.items()}
        self.note('plane',[1/a])
        bp=substitution(plane);q=bp(qs[55]);lead=q[(2,2)]
        self.note('monic_quadratic',[1/lead]);q=scale(q,1/lead)
        print('binary conic',q,flush=True)
        print('full-space cubic syzygy',flush=True)
        sy=solve(basis({i:qs[i] for i in SY}),qs[192]);sy={i:-c for i,c in sy.items()};sy[192]=one
        ck={}
        for i,c in sy.items():ck=add(ck,scale(qs[i],c))
        assert not ck
        self.note('cubic_syzygy',sy.values())
        v1p={j:bp(v) for j,v in v1.items()};v2p={j:bp(v) for j,v in v2.items()};first=substitution(v1p)
        cub={}
        for i in sorted(set(sy)|set(LIN)):
            _,Q,C=raw[i];row=first(C)
            for (j,k),c in Q.items():row=add(row,scale(add(mul(v1p[j],v2p[k]),mul(v1p[k],v2p[j])),c))
            cub[i]=row
        cub=correct(cub);r={}
        for i,c in sy.items():r=add(r,scale(cub[i],c))
        for m,j in [((2,2,2),2),((2,2,15),15)]:
            if m in r:r=sub(r,mul(q,{(j,):one}),r[m])
        self.note('monic_cubic',[1/r[(2,15,15)]])
        r=scale(r,1/r[(2,15,15)])
        k=r.get((15,15,15),R(0));B=q.get((2,15),R(0));C=q.get((15,15),R(0));obs=k*k-B*k+C
        print('resultant factored',obs.n.factor(),obs.d.factor(),flush=True)
        self.value={'B':B,'C':C,'k':k,'obstruction':obs}
        for ky,fs in self.fac.items():print(ky,sorted(fs),flush=True)
        return self
def derive():
    idx=sorted(set(LIN+[j for row in SQ for j in row]+SY+[192,55]))
    raw={i:jets(v) for i,v in necessary(idx).items()}
    print('symbolic jets ready',flush=True)
    return Proof(raw).run()
if __name__=='__main__':
    o=derive(); fn=Path('forms.json')
    fn.write_text(json.dumps({'forms':{k:[str(x.n),str(x.d)] for k,x in o.value.items()},'factors':{k:sorted(v) for k,v in o.fac.items()}},indent=2))
