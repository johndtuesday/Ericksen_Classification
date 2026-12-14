"""Verify the relative initial forms, all power identities, and their exact domains."""
from pathlib import Path
from relative import *
from confluent import cof, ev as minus
from plus import plus
from progminus import at as progression
import flint
BASE=Path(__file__).resolve().parent
C=BASE/'certificates'
def load(name):return json.loads((C/(name+'.json')).read_text())
def unpack(n,d):return R(flint.fmpq_mpoly(n,K),flint.fmpq_mpoly(d,K))
def poly(st):return flint.fmpq_mpoly(st,K)
def facts(P):
    assert P
    return {str(f/f.leading_coefficient()) for f,n in P.factor()[1]}
def allowed(*p):return set().union(*(facts(t if isinstance(t,flint.fmpq_mpoly) else poly(t)) for t in p))
def check(set1,set2):
    assert set1<=set2,sorted(set1-set2)
def powers(rows,forms,certificate,cuts=None):
    """A power is reduced only after the preceding vanishing directions have been established."""
    if cuts:
        names=set(i for row in rows.values() for m in row for i in m)
        mapping={i:{(i,):one} for i in names}
        for i,(j,c) in cuts.items():mapping[int(i)]={(j,):R(c)}
        restrict=substitution(mapping);rows={i:restrict(q) for i,q in rows.items()}
    factors=set()
    assert len(forms)==len(certificate)
    for (pivot,form),rec in zip(forms,certificate):
        if len(rec)==2:
            idx,terms=rec;degree=2;terms=[[i,[],n,d] for i,n,d in terms]
        else:idx,degree,terms=rec
        assert idx==pivot and form[(pivot,)].n.is_one() and form[(pivot,)].d.is_one()
        error={():one}
        for h in range(degree):error=mul(error,form)
        for i,m,n,d in terms:
            c=unpack(n,d);factors|=facts(c.d)
            error=sub(error,mul(rows[i],{tuple(m):one}),c)
        assert not error,('power identity',idx)
        names=set(i for row in rows.values() for m in row for i in m)
        mapping={i:{(i,):one} for i in names}
        mapping[pivot]={m:-c for m,c in form.items() if m!=(pivot,)}
        restrict=substitution(mapping);rows={i:restrict(q) for i,q in rows.items()}
    return factors
def ids2(data):return {i for j,terms in data for i,_,_ in terms}
def ids3(data):return {i for j,d,terms in data['powers'] for i,m,n,den in terms}
def independent_forms(data):return [(j,{(j,):one}) for j,d,w in data['powers']]
def normalden(tri):return {str(c.d):c.d for r,w in tri.values() for c in w.values()}
def main():
 a,s,u=A,S,U;b=a*a;g=s*(u-1)*b;h=s-u;eta=u-1;gm=g-h;gp=g+h
 ordinary=load('relcert');alternate=load('alt11')
 Q,Z,T=basic(ids2(ordinary)|{i for i,n,d in alternate})
 unit=allowed(a,s,u,s-1,u-1,h,gm,gp)
 den=set.union(*(facts(d) for d in normalden(T).values()))
 check(den,unit)
 forms=[(13,{(13,):one}),(9,{(9,):one}),(6,{(6,):one}),(11,{(11,):one,(15,):1/(2*R(a))}),(7,{(7,):one,(15,):-1/(2*R(a))}),(15,{(15,):one})]
 assert set(Z)=={j for j,r in forms}
 check(powers(Q,forms,ordinary),unit|allowed(h*b-eta))
 alt=[(j,alternate if j==11 else w) for j,w in ordinary]
 check(powers(Q,forms,alt),unit|allowed(g+5*h,9*h*b+41*eta))
 print('Ordinary angles: six powers on both covers verified.')
 pos=load('pluscert');Q,Z,T=basic(ids2(pos),lin=[0,7,18,40,52,55,79],cuts=(4,15))
 unit=allowed(a,s,s-1,b-1,s*b-1)
 for d in normalden(T).values():check(facts(plus(R(d)).n),unit)
 Q={i:{m:w for m,c in q.items() if (w:=plus(c))} for i,q in Q.items()}
 form=[(j,{(j,):one,(11,):one} if j==7 else {(j,):one}) for j,w in pos]
 assert set(Z)=={j for j,r in form}
 r=s*b*b
 check(powers(Q,form,pos),unit|allowed(r-1,122*r*r+161*r+6))
 print('Positive-sign pivot: all six squares and original normal inversions verified.')
 neg=load('genminus');pg=load('progminuscert')
 aud=set();Q,y,T=cof(ids3(neg)|ids3(pg),audit=aud)
 unit=allowed(a,s,s-1,b+1,s*b+1)
 for st in aud:check(facts(minus(R(poly(st))).n),unit)
 check(powers(Q,independent_forms(neg),neg['powers'],neg['cuts']),unit|allowed(s+1,r-1))
 Qp={i:{m:w for m,c in q.items() if (w:=progression(c))} for i,q in Q.items()}
 check(powers(Qp,independent_forms(pg),pg['powers'],pg['cuts']),allowed(a,b+1,b-11))
 for rec in [neg,pg]:
    assert {int(i) for i in rec['cuts']}|{j for j,d,w in rec['powers']}=={2,4,6,7,8,9,11,14,15}
 print('Negative-sign pivot: confluent cancellations and both power certificates verified.')
def endpoints():
    from end import end
    from coverend import cover,h,u
    import sympy as sp
    import attachment
    names=['endC3','endC5','endC4']
    recs=[load(n) for n in names]
    audit=set()
    h2=load('h2cert15')
    Q=end(set().union(*(ids3(z) for z in recs+[h2])),audit)
    check(audit,allowed(S,U,S-1,U-1,S-U))
    for name,z in zip(names,recs):
        assert {int(i) for i in z['cuts']}|{j for j,d,w in z['powers']}=={2,3,4,6,9,11,13,14,15,16}
        powers(Q,independent_forms(z),z['powers'],z['cuts'])
        print(name,'endpoint powers verified.')
    rs=cover([C/(n+'.json') for n in names])
    # Independent direct rational-function certificate on the entire gap h=2.
    def at2(c):
        if not c:return zero
        n=c.n.compose(2*U-1,U,A,ctx=K);d=c.d.compose(2*U-1,U,A,ctx=K)
        assert d
        return R(n,d)
    Q2={i:{m:w for m,c in q.items() if (w:=at2(c))} for i,q in Q.items()}
    assert {int(i) for i in h2['cuts']}|{j for j,d,w in h2['powers']}=={2,3,4,6,9,11,13,14,15,16}
    used=powers(Q2,independent_forms(h2),h2['powers'],h2['cuts'])
    check(used,allowed(U,U-1,2*U-1,17447*U-4688))
    assert 2*4688<17447
    print('Entire admissible gap h=2 covered in characteristic zero.',flush=True)
    g=sp.Poly(357728*u**3-9043581*u**2+6872194*u-1386712,u,domain=sp.QQ)
    assert rs==[(h-2,[g.monic().as_expr(),h-2])] and g.is_irreducible
    assert int(g.eval(30))%101==0 and int(g.diff().eval(30))%101!=0
    attachment.P=101
    counts,tail=attachment.test(59,30,0,4)
    assert counts==[1,9,15,5,0] and not tail
    print('Endpoint cover and the good reduction of the last cubic verified.')
if __name__=='__main__':
    main()
    endpoints()
    print('PASS: all cylinder charts.')
