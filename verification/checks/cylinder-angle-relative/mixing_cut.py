"""Cylinder normal graph with the planar mixing fixed and all transverse brackets free."""
from symbolic import necessary, jets, LIN, R, A
from derive import add, sub, scale, mul, substitution, basis, solve, Proof as SectionProof
import json
from pathlib import Path
SQ=[[156],[1,3,10,13,21,24,41,51,54,55,178],[4,15,43,48,51,60,109,134],[5,29]]
SY=[32,35,53,56,80,90,113]
class Proof(SectionProof):
    def run(self):
        ids=self.raw;raw=self.raw;ix=list(range(2,17))
        linear={i:{m[0]:c for m,c in L.items()} for i,(L,_,_) in raw.items()}
        tri=basis({i:linear[i] for i in LIN})
        for j in sorted(tri,reverse=True):
            q,c=tri[j]
            for k in sorted(tri):
                if k>=j:break
                v,w=tri[k];t=v.get(j,0)
                if t:tri[k]=(sub(v,q,t),sub(w,c,t))
        free=sorted(set(ix)-set(tri));assert free==[2,4,6,7,9,11,13,15]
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
        forms=[{(13,):one},{(9,):one},{(11,):one,(15,):1/(2*a)},{(7,):one,(4,):a,(15,):-1/(2*a)}]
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
        # Reparametrize the surviving plane by z2=x,z4=-w/a,z6=y,z7=w+t/(2a),z15=t.
        basis4={j:{(j,):one} for j in free}
        basis4[7]={(7,):one,(15,):1/(2*a)}
        kf=substitution(basis4);plane={j:kf(v) for j,v in plane.items()}
        bp=substitution(plane)
        qy=bp(qs[1]);d=qy[(6,6)]; self.note('monic_y',[1/d]);qy=scale(qy,1/d)
        assert set(qy)<={(6,6),(7,7)}
        q=bp(qs[55]);l=q[(2,2)];self.note('monic_quadratic',[1/l]);q=scale(q,1/l)
        q=sub(q,qy,q.get((6,6),0))
        print('reduced four-variable quadrics ready',flush=True)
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
        cub_basis=basis({i:mul(h,{(j,):one}) for i,(h,j) in enumerate((h,j) for h in (q,qy) for j in (2,6,7,15))})
        for j,(v,_) in sorted(cub_basis.items()):
            if r.get(j,0):r=sub(r,v,r[j])
        print('cubic monomials',list(r),flush=True)
        l=r[(2,15,15)]
        self.note('monic_cubic',[1/l]);r=scale(r,1/l)
        self.value={'M':-qy[(7,7)]}
        self.value.update({'q_'+('_'.join(map(str,m))):v for m,v in q.items()})
        self.value.update({'c_'+('_'.join(map(str,m))):v for m,v in r.items()})
        for ky,fs in self.fac.items():print(ky,sorted(fs),flush=True)
        return self
def derive():
    idx=sorted(set(LIN+[j for row in SQ for j in row]+SY+[192,55,1]))
    raw={i:jets(v,None) for i,v in necessary(idx).items()}
    print('symbolic jets ready',flush=True)
    return Proof(raw).run()
if __name__=='__main__':
    o=derive(); fn=Path('plane_forms.json')
    fn.write_text(json.dumps({'forms':{k:[str(x.n),str(x.d)] for k,x in o.value.items()},'factors':{k:sorted(v) for k,v in o.fac.items()}},indent=2))
