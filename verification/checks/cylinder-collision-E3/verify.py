"""Rebuild the ambient polynomial rows and check the archived witnesses coefficient by coefficient."""
from pathlib import Path
import json
import flint
from compute import R,K,A,one,zero,free,vv,add,sub,scale,mul,evaluate,substitution,normal_data
from crossing import direction,specialize
from progression import progression_rows
from cover import check_ordinary_cover
from Kpoints import factors_and_units,check as check_crossing_root
from pgpoints import polynomials,check as check_progression_root


def load(name):
    return json.loads(Path(name+'.json').read_text())


def unpack(n,d):
    return R(flint.fmpq_mpoly(n,K),flint.fmpq_mpoly(d,K))


def verify_quartic(weights,raw,point):
    lower={};fourth=zero;denominators=set()
    for i,j,n,d in weights:
        coefficient=unpack(n,d)
        denominators.update(str(f/f.leading_coefficient()) for f,_ in coefficient.d.factor()[1])
        q,c,v=raw[i]
        if j:
            slot=free[j-1]
            poly={tuple(sorted(m+(slot,))):w for m,w in q.items()}
            value=point[slot]*evaluate(c,point)
        else:
            poly=q|c
            value=v
        lower=add(lower,scale(poly,coefficient))
        fourth=fourth+coefficient*value
    assert not lower
    return fourth,sorted(denominators)


def verify_powers(raw,conditions,records,mode):
    q={i:data[0] for i,data in raw.items()};coords=free[:]
    assert len(conditions)==len(records)
    for (slot,form),rec in zip(conditions,records):
        if mode=='crossed':
            pivot,degree,terms=rec
        else:
            pivot,terms=rec;degree=2
            terms=[[i,[],n,d] for i,n,d in terms]
        assert slot==pivot
        error=form
        for _ in range(degree-1):error=mul(error,form)
        for i,mon,n,d in terms:error=sub(error,mul(q[i],{tuple(mon):one}),unpack(n,d))
        assert not error
        coords.remove(pivot)
        graph={j:{(j,):one} for j in coords}
        graph[pivot]={(j,):-c/form[(pivot,)] for (j,),c in form.items() if j!=pivot}
        restrict=substitution(graph)
        q={j:restrict(v) for j,v in q.items()}
    return coords


def replay():
    c1,c2,ck=[load(k) for k in ['certA','certB','Kquartic']]
    ksq=load('Kquadratic');psq=load('pgsquare');pc=load('pgcert')
    ids={i for cert in (c1,c2,ck) for i,j,n,d in cert['weights']}
    ids.update(i for _,_,terms in ksq for i,mon,n,d in terms)
    ambient=normal_data(ids)
    for c in (c1,c2):
        value,factors=verify_quartic(c['weights'],ambient,vv)
        assert not(value-one) and factors==c['denominators']
    check_ordinary_cover()

    data=specialize(ambient);v=direction()
    conditions=[(j,{(j,):one} if not v[j] else {(j,):one,(15,):-v[j]}) for j in (13,9,6,11,7,2)]
    assert verify_powers(data,conditions,ksq,'crossed')==[15]
    val,factors=verify_quartic(ck['weights'],data,v)
    assert not (val-one) and factors==ck['denominators']
    fs,h=factors_and_units()
    assert len(fs)==6
    for f in fs:check_crossing_root(f,h)
    print('Crossed-pivot curve complete.',flush=True)

    ids={i for c in pc for i,j,n,d in c['weights']}
    ids.update(i for _,terms in psq for i,n,d in terms)
    samples,linear_denoms=progression_rows(ids)
    assert linear_denoms==load('pg4_lin')==['a','a + 1','a - 1']
    conditions=[(6,{(6,):one}),(9,{(9,):one}),(13,{(13,):one}),
                (7,{(7,):one,(11,):one}),(11,{(11,):one,(15,):one/(2*R(A))})]
    assert verify_powers(samples[0],conditions,psq,'progression')==[2,15]
    pol=[]
    for c in pc:
        polynomial=[unpack(n,d) for n,d in c['quartic']];pol.append(polynomial)
        for j,raw in enumerate(samples):
            point={2:R(j),6:zero,7:one/(2*R(A)),9:zero,11:-one/(2*R(A)),13:zero,15:one}
            val,_=verify_quartic(c['weights'],raw,point)
            assert not (val-sum((n*j**i for i,n in enumerate(polynomial)),zero))
    assert len(pol)==3 and all(not (v-(1 if i==2 else 0)) for i,v in enumerate(pol[0]))
    assert not (pol[1][4]-R(A**4,84*A**4-1325*A**2+84))
    assert not (pol[2][0]-one)
    fs=polynomials();assert len(fs)==5
    for f in fs:check_progression_root(f)
    print('Geometric-progression collision complete. All E3 strata passed.',flush=True)


if __name__=='__main__':replay()
