"""Symbolic ambient coframe equations, Taylor expanded only after spatial differentiation."""
from functools import lru_cache
from math import comb
from pathlib import Path
import flint
import sympy as sp
from circuit import RAW
K=flint.fmpq_mpoly_ctx.get(['s','u','a'])
X=flint.fmpq_mpoly_ctx.get(['s','u']+['x'+str(i) for i in range(17)])
S,U,A=K.gens()
s,u,*z=X.gens()
one=X.constant(1);zero=X.constant(0)
def sumfrac(pairs):
    n,d=zero,one
    for t,e in pairs:
        if not t:continue
        if d==e:n+=t;continue
        g=d.gcd(e);v=e//g;n=n*v+t*(d//g);d*=v
    if not n:return zero,one
    if not d.is_constant():
        g=n.gcd(d);n=n//g;d=d//g
    lc=d.leading_coefficient()
    return n/lc,d/lc
def times(x,y):return x[0]*y[0],x[1]*y[1]
def lift(f):
    return X.from_dict({(i,j)+(0,)*17:flint.fmpq(int(v.p),int(v.q)) for (i,j),v in f.terms()})
ss,uu,hh=sp.symbols('s u h')
@lru_cache(None)
def coefficient(expr):
    f=sp.cancel(sp.sympify(expr).subs(hh,(ss-1)/(uu-1)))
    n,d=f.as_numer_denom()
    return tuple(lift(sp.Poly(x,ss,uu,domain=sp.QQ)) for x in (n,d))
@lru_cache(None)
def mon(m):
    return z[m[0]]*mon(m[1:]) if m else one
def blocks():
    out={}
    for name,(_,_,items) in RAW.items():
        b={}
        for i,j,terms in items:
            v=sumfrac((mon(tuple(m))*coefficient(c)[0],coefficient(c)[1]) for m,c in terms)
            if v[0]:b.setdefault(i,{})[j]=v
        out[name]=b
    return out
def col(b):return {i:r[0] for i,r in b.items()}
nil=(zero,one)
def mult(mat,v):
    return {i:sumfrac(times(c,v[j]) for j,c in row.items() if j in v) for i,row in mat.items()}
def model():
    b=blocks()
    Y,E=col(b['Y']),col(b['E']);B={}
    for i in range(3):
        g=mult(b['J'],{j:Y[9*i+j] for j in range(9) if 9*i+j in Y})
        n=mult(b['N'],{j:E[6*i+j] for j in range(6) if 6*i+j in E})
        B.update({27*i+j:sumfrac([g.get(j,nil),n.get(j,nil)]) for j in g.keys()|n.keys()})
    B.update({81+j:v for j,v in mult(b['C'],E).items()})
    T=mult(b['T'],B)
    fields=[[b.get(i*n+j,nil) for b,n in ((Y,9),(E,6),(T,2)) for j in range(n)] for i in range(3)]
    seed=list(col(b['low']).values())+list(mult(b['L'],B).values())
    print('seed length',len(seed),flush=True)
    return fields,seed
def derivative(v,i,F):
    n,d=v
    return sumfrac((n.derivative(2+j)*p,d*q) for j,(p,q) in enumerate(F[i]) if p)
def necessary(ids):
    F,seed=model()
    assert len(seed)==52
    out={}
    for idx in ids:
        if idx<52:v=seed[idx]
        elif idx<58:
            i,j,st=((0,1,0),(0,2,3),(1,2,6))[(idx-52)//2]
            t=15+(idx-52)%2
            n,d=derivative(F[i][t],j,F)
            v=sumfrac([derivative(F[j][t],i,F),(-n,d)]+[(-z[st+k]*F[k][t][0],F[k][t][1]) for k in range(3)])
        else:
            q,i=divmod(idx-58,3)
            v=derivative(seed[q],i,F)
        out[idx]=v
    spectrum_units={str(f/f.leading_coefficient()) for f in (s,u,s-one,u-one,s-u)}
    for denominator in {str(d):d for n,d in out.values()}.values():
        for f,_ in denominator.factor()[1]:
            assert str(f/f.leading_coefficient()) in spectrum_units
    return out

class R:
    """Reduced rational function of the two labeled stretches and the mixing parameter."""
    __slots__=('n','d')
    def __init__(self,n,d=None):
        if isinstance(n,R): self.n,self.d=n.n,n.d;return
        n=n if isinstance(n,flint.fmpq_mpoly) else K.constant(n)
        if d is None or d.is_one() or not n:self.n,self.d=n,K.constant(1);return
        if d.is_constant():self.n,self.d=n/d.leading_coefficient(),K.constant(1);return
        g=n.gcd(d);d=d//g;n=n//g;lc=d.leading_coefficient()
        self.n,self.d=n/lc,d/lc
    def __bool__(self):return bool(self.n)
    def __neg__(self):
        x=object.__new__(R);x.n,x.d=-self.n,self.d;return x
    def __add__(x,y):
        if not y:return x
        if not x:return y
        if not isinstance(y,R):y=R(y)
        if x.d==y.d:return R(x.n+y.n,x.d)
        g=x.d.gcd(y.d);v=y.d//g
        return R(x.n*v+y.n*(x.d//g),x.d*v)
    __radd__=__add__
    def __sub__(x,y):return x+(-y)
    def __rsub__(x,y):return (-x)+y
    def __mul__(x,y):
        if not isinstance(y,R):y=R(y)
        return R(x.n*y.n,x.d*y.d)
    __rmul__=__mul__
    def __truediv__(x,y):
        if not isinstance(y,R):y=R(y)
        if not y:raise ZeroDivisionError
        return R(x.n*y.d,x.d*y.n)
    def __rtruediv__(x,y):return R(y)/x
    def __repr__(self):
        return str(self.n) if self.d.is_one() else '('+str(self.n)+')/('+str(self.d)+')'

def jets(v,cut=4):
    n,d=v
    assert all(not any(ex[2:]) for ex,_ in d.terms())
    den=K.from_dict({ex[:2]+(0,):co for ex,co in d.terms()})
    rr=[{} for _ in range(4)]
    for e,c in n.terms():
        ex=e[2:]
        if cut is not None and ex[cut]:continue
        mon=tuple(j for j in range(2,17) if j!=9 for _ in range(ex[j]))
        if len(mon)>3:continue
        for k in range(min(3-len(mon),ex[9])+1):
            m=tuple(sorted(mon+(9,)*k))
            p=e[:2]+(ex[0]+ex[9]-k,)
            di=rr[len(m)].setdefault(m,{})
            di[p]=di.get(p,0)+c*comb(ex[9],k)*(-1)**(ex[9]-k)
    assert all(not K.from_dict(di) for di in rr[0].values())
    return [{m:R(p,den) for m,di in part.items() if (p:=K.from_dict(di))} for part in rr[1:]]
LIN=[0,7,18,40,44,52,79]
QUAD=[1,3,10,13,21,24,32,35,41,51,53,54,55,80,113,178]
CUB=[192]
if __name__=='__main__':
    ids=sorted(set(LIN+QUAD+CUB))
    data=necessary(ids);print('ambient polynomials',[(i,len(data[i][0])) for i in ids],flush=True)
    out={i:jets(v) for i,v in data.items()}
    print('jets',[(i,tuple(map(len,j))) for i,j in out.items()],flush=True)
