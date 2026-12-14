"""Rebuild the reduced equations, then verify their archived square minors modulo 29.
Use --reselect to reconstruct the rectangular matrices and independently select rows.
"""
import argparse
from functools import lru_cache
from itertools import product
from pathlib import Path
import json
import flint
import sympy as sp
from circuit import RAW, Circuit, col, multiply, rhs
from symbols import Q_PIVOTS

ROOT=Path(__file__).resolve().parent
P=29
h,u=sp.symbols("h u")
def benchmark(s):
    value=sp.cancel(sp.sympify(s).subs({h:-sp.Rational(1,4),u:4}))
    return int(value.p)*pow(int(value.q),-1,P)%P


def equations(model,v):
    support=tuple(i for i,c in enumerate(v) if c)
    slots,rows,_=Q_PIVOTS[support]
    axis=len(support)==1
    names=['X','Y','Z','U','V','W','l','gamma'] + (['freeq'] if axis else [])
    ring=flint.nmod_mpoly_ctx.get(names,P)
    X,Y,Z,U,V,W,scale,gamma=ring.gens()[:8]
    n=(1,13,2)
    assert sum(i*i for i in n)%P==0 and (4*n[0]**2+n[1]**2+pow(4,-1,P)*n[2]**2)%P==0
    x=[-Y,2*X+scale,U,-Z,V,-3*X-scale,W,-2*Z-2*scale,-3*Y-13*scale]
    zero,one=ring.constant(0),ring.constant(1)
    state=x+[zero]*8
    if axis:
        j=next(iter(set(range(6))-set(slots)))
        state[9+j]=ring.gens()[-1]

    def incidence(name,values,width,euler):
        block=col(model.evaluate([name],values)[name])
        return [sum((v[k]*block.get(width*k+i,zero) for k in range(3)),zero)+gamma*e
                for i,e in enumerate(euler)]

    def solve(name,width,euler,indices,pivot):
        initial=incidence(name,state,width,euler)
        cols=[]
        for j in indices:
            sample=state[:];sample[j]+=one
            delta=[z-y for z,y in zip(incidence(name,sample,width,euler),initial)]
            assert all(all(not any(m) for m in p.to_dict()) for p in delta)
            cols.append([int(p.to_dict().get((0,)*len(names),0)) for p in delta])
        matrix=flint.nmod_mat([[column[i] for column in cols] for i in pivot],P)
        inv=matrix.inv()
        for k,j in enumerate(indices):
            state[j]=-sum((int(inv[k,p])*initial[i] for p,i in enumerate(pivot)),zero)
        values=incidence(name,state,width,euler)
        assert all(not values[i] for i in pivot)
        return values

    first=solve('Y',9,x,[9+i for i in slots],rows)
    tp=(0,4) if v[2] else ((2,3) if v[1] else (1,5))
    second=solve('E',6,[2*z for z in state[9:15]],(15,16),tp)
    V0=model.evaluate(RAW,state)
    y,e=col(V0['Y']),col(V0['E'])
    H=rhs(y,e,V0['J'],V0['N'],V0['C']); t=multiply(V0['T'],H)
    third=[sum((v[k]*t.get(2*k+i,zero) for k in range(3)),zero)+3*gamma*state[15+i] for i in range(2)]
    gs={**{'x'+str(i):z for i,z in enumerate(first) if z},
        **{'q'+str(i):z for i,z in enumerate(second) if z},
        **{'t'+str(i):z for i,z in enumerate(third) if z},
        **{'L'+str(i):z for i,z in col(V0['low']).items() if z},
        **{'B'+str(i):z for i,z in multiply(V0['L'],H).items() if z}}
    for j in range(3):
        vel=[table.get(j*n+k,zero) for table,n in ((y,9),(e,6),(t,2)) for k in range(n)]
        diff=model.evaluate(['Y','E','J','N','C'],state,vel)
        da=rhs(col(diff['Y']),col(diff['E']),V0['J'],V0['N'],V0['C'])
        db=rhs(y,e,diff['J'],diff['N'],diff['C'])
        derivative={k:da.get(k,zero)+db.get(k,zero) for k in da.keys()|db.keys()}
        gs.update({f'D{j}B{i}':z for i,z in multiply(V0['L'],derivative).items() if z})
    return {k:p.to_dict() for k,p in gs.items()},(1,)*8+((2,) if axis else ())


@lru_cache(None)
def monomials(weights,degree):
    if not weights:return [()] if degree==0 else []
    w=weights[0]
    return [(i,)+m for i in range(degree//w+1) for m in monomials(weights[1:],degree-i*w)]

def check_file(model,path,reselect=False):
    doc=json.loads(path.read_text()); v=doc['direction']; D=doc['degree']
    assert doc['prime']==P and D==6 and min(doc['det'],P-doc['det'])>0
    gs,wt=equations(model,v)
    cols=monomials(wt,D); pure=(0,)*7+(D,)+( (0,) if len(wt)==9 else () )
    ids={m:i for i,m in enumerate(c for c in cols if c!=pure)}
    def terms(key,ex):
        for m,a in gs[key].items():
            n=tuple(i+j for i,j in zip(m,ex))
            assert n!=pure
            yield ids[n],int(a)
    size=len(ids); labels=doc['rows']
    assert len(labels)==size
    M=flint.nmod_mat(size,size,P)
    for i,(key,ex) in enumerate(labels):
        for j,a in terms(key,ex):M[i,j]=a
    actual=int(M.det());assert actual==doc['det']
    if reselect:
        lab=[]
        for key,poly in gs.items():
            degrees={sum(w*e for w,e in zip(wt,m)) for m in poly}
            assert len(degrees)==1
            lab.extend((key,x) for x in monomials(wt,D-degrees.pop()))
        N=flint.nmod_mat(size,len(lab),P)
        for i,(key,ex) in enumerate(lab):
            for j,a in terms(key,ex):N[j,i]=a
        assert N.rank()==size
    print(f"{tuple(v)}: {size} x {size}, determinant {actual} modulo {P}",flush=True)

if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--reselect',action='store_true')
    cli.add_argument('--one',action='store_true',help='only replay the (1,1,1) direction')
    args=cli.parse_args()
    model=Circuit(benchmark)
    files=sorted((ROOT/'witnesses').glob('*.json'))
    directions={tuple(json.loads(p.read_text())['direction']) for p in files}
    expected={v for v in product((0,1,-1),repeat=3) if next((i for i in v if i),0)==1}
    expected.update((2,b,c) for b in (13,-13) for c in (1,-1))
    assert len(files)==17 and directions==expected
    for path in files:
        if not args.one or path.name.endswith('_1_1_1.json'):check_file(model,path,args.reselect)
