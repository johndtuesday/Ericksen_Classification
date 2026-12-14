"""Replay the remaining closed points of the crossed-pivot curve at split good primes."""
from crossing import *
import sympy as sy
import flint,attachment
def factors_and_units():
    rec=json.loads(Path('Kquadratic.json').read_text());qu=json.loads(Path('Kquartic.json').read_text())
    den=[d for _,_,terms in rec for _,_,_,d in terms]+[d for _,_,_,d in qu['weights']]
    H=sy.Symbol('h'); seen=set()
    for st in set(den):
        zz=sy.sympify(st.replace('^','**'),locals={'s':H})
        for f,_ in sy.factor_list(zz)[1]:seen.add(sy.Poly(f,H).monic().as_expr())
    bad=[H-15,H-7,H-1,H+1,3*H+11,H*H-2*H+29,3*H*H+22*H-109]
    return sorted(seen-{sy.Poly(i,H).monic().as_expr() for i in bad},key=str),H
def check(f,x):
    primitive=sy.Poly(f,x).clear_denoms(convert=True)[1].primitive()[1]
    for p in sy.primerange(101,5000):
        p=int(p)
        if int(primitive.LC())%p==0:continue
        fac=flint.nmod_poly([int(i)%p for i in reversed(primitive.all_coeffs())],p)
        for g,e in fac.factor()[1]:
            if g.degree()!=1 or e!=1:continue
            hv=-int(g[0])*pow(int(g[1]),-1,p)%p
            def frac(n,d):return int(n(hv))*pow(int(d(hv))%p,-1,p)%p
            try:
                b=frac(bn,bd);s=frac(sn,sd);u=4*(hv-1)*(hv+1)*pow((hv-15)*(hv-7),-1,p)%p
            except ValueError:continue
            if len({0,1,s,u})<4 or not b:continue
            aa=sy.sqrt_mod(b,p,all_roots=True)
            if len(aa)!=2:continue
            attachment.P=p;hs=[]
            for a in aa:
                counts,tail=attachment.test(s,u,int(a),4)
                if not (counts+tail)[-1]==0:break
                hs.append(counts+tail)
            if len(hs)==2:
                print('PASS',primitive.as_expr(),p,hv,s,u,aa,hs,flush=True);return
    raise ValueError(f)
if __name__=='__main__':
    fs,x=factors_and_units();print('candidate polynomials',len(fs),fs,flush=True)
    for f in fs:check(f,x)
