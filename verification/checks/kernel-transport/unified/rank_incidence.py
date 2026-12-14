"""Export the unified incidence and audit its transport law on exact controls."""
from itertools import combinations
from pathlib import Path
import argparse
import json
import sympy as sp
from sympy.polys.rings import ring

def build(path, modulus=0):
    data=json.loads(Path(path).read_text())
    names=("A0 A1 A2 B0 B1 B2 C0 C1 C2 q0 q1 q2 q3 q4 q5 t0 t1 u0 u1 u2 gamma")
    domain=sp.GF(modulus) if modulus else sp.QQ
    R,*z=ring(names,domain)
    S=z[:17]
    u,gamma=z[17:20],z[20]
    def row(items):
        return R.from_dict({tuple(m)+(0,)*4:domain(n)/domain(d) for m,n,d in items})
    F=[[row(item) for item in fields] for fields in data['fields']]
    weights=(1,)*9+(2,)*6+(3,)*2
    E=[w*s for w,s in zip(weights,S)]
    def bracket(i,j,k):
        if i==j:return R.zero
        if i>j:return -bracket(j,i,k)
        return S[3*((0,1),(0,2),(1,2)).index((i,j))+k]
    uf=[[gamma*int(i==k)+sum(u[a]*bracket(a,i,k) for a in range(3))
         for k in range(3)] for i in range(3)]
    def derive(p,vals):
        return sum((p.diff(var)*val for var,val in zip(z,vals) if val),R.zero)
    def base(p,i):
        return derive(p,F[i])
    def lifted(p,i):
        return derive(p,F[i]+uf[i]+[R.zero])
    M=[sum(u[i]*F[i][j] for i in range(3))+gamma*E[j] for j in range(17)]
    def defect(i,j,k):
        return base(F[j][k],i)-base(F[i][k],j)-sum(bracket(i,j,a)*F[a][k] for a in range(3))
    return R,S,u,gamma,F,E,M,defect,uf,base,lifted

def main():
    p=argparse.ArgumentParser()
    p.add_argument('--model',default=str(Path(__file__).resolve().parents[1]/'similarity'/'benchmark_model.json'))
    p.add_argument('--modulus',type=int,default=0)
    p.add_argument('--output')
    args=p.parse_args()
    R,S,u,gamma,F,E,M,B,uf,base,lifted=build(args.model,args.modulus)
    N=range(3)
    for i in N:
        for k in range(17):
            grad=sum((F[i][k].diff(s)*m for s,m in zip(S,M)),R.zero)
            discrepancy=lifted(M[k],i)-grad-sum(u[j]*B(i,j,k) for j in N)
            assert not discrepancy,(i,k)
    print('Exact incidence transport checked in all 51 channels.')
    for axial_bracket in [None,1]:
        S0=[0]*17
        if axial_bracket is not None:
            S0[axial_bracket]=-1
        subs=dict(zip(R.symbols[:17],S0))
        A=sp.Matrix([[F[i][j].as_expr().subs(subs) for i in N]+[E[j].as_expr().subs(subs)]
                     for j in range(17)])
        rank=A.rank()
        assert rank==int(axial_bracket is not None)
        assert all(not B(i,j,k).as_expr().subs(subs) for i,j in combinations(N,2)
                   for k in range(17))
        print('Affine origin' if axial_bracket is None else 'Cylindrical control',
              'augmented rank',rank,'kernel dimension',4-rank)
    if args.output:
        payload={'variables':list(map(str,R.symbols)),
                 'incidence':[str(m.as_expr()) for m in M],
                 'bracket_defects':[str(B(i,j,k).as_expr()) for i,j in combinations(N,2)
                                    for k in range(17) if B(i,j,k)],
                 'lifted_frame':[list(map(lambda f:str(f.as_expr()),F[i]+uf[i]+[R.zero])) for i in N]}
        Path(args.output).write_text(json.dumps(payload,separators=(',',':')))

if __name__=='__main__':
    main()
