"""Assemble the Jacobian at the null Heisenberg family over Q(h,u)."""
import sys,json
from pathlib import Path
import sympy as s
from sympy.polys.fields import field
from functools import lru_cache
from time import perf_counter
root=Path(__file__).resolve().parent
sys.path.insert(0,str(root))
from circuit import RAW
F,h,u=field('h,u',s.QQ)
H,U=s.symbols("h u")
@lru_cache(None)
def coeff(c):
    return F.from_expr(s.sympify(c))
# A pure character term stands for L^(idx%2) M^(idx//2) times its coefficient.
def add(A,B):
    if not A:return B
    if not B:return A
    i,a=A;j,b=B
    assert i==j,(i,j)
    n=a+b
    return (i,n) if n else None
def prod(A,B):
    if not A or not B:return None
    i,a=A;j,b=B;k=i&j
    return (i^j,a*b*((h-1) if k&1 else 1)*(-h if k&2 else 1))
one=(0,F.one); neg=(0,-F.one)
bb=[one,(1,F.one),(2,F.one)]
st=[prod(bb[2],t) for t in bb]+[prod(neg,prod(bb[1],t)) for t in bb]+[prod(bb[0],t) for t in bb]+[None]*8
axes=[3,2,1];br=[axes[i]^axes[j]^axes[k] for i,j in [(0,1),(0,2),(1,2)] for k in range(3)]
qr=[axes[j//9]^br[j%9] for j in [10,18,19,23,24,26]]
ts=[axes[j//6]^qr[j%6] for j in [12,16]];sc=br+qr+ts
@lru_cache(None)
def mon(m):
    return prod(st[m[0]],mon(m[1:])) if m else one
def block(name,k=-1):
    out={}
    for i,j,terms in RAW[name][2]:
        a=None
        for m,z in terms:
            if k<0:q=mon(tuple(m))
            elif k in m:
                m=list(m); count=m.count(k);m.remove(k);q=prod((sc[k],F(count)),mon(tuple(m)))
            else:continue
            if q:a=add(a,prod(q,(0,coeff(z))))
        if a:out[(i,j)]=a
    return out
def mv(M,v):
    out={}
    for (i,j),t in M.items():
        if v.get(j):
            z=add(out.get(i),prod(t,v[j]))
            if z:out[i]=z
            else:out.pop(i,None)
    return out
def column(D):
    return {i:z for (i,_),z in D.items()}
def seg(v,i,n):
    return {k:z for k in range(n) if (z:=v.get(i*n+k))}
def build():
    assert not column(block('Y')) and not column(block('E')) and not column(block('low'))
    J,N,C,L=[block(s) for s in ('J','N','C','L')]
    mat={}
    for k in range(17):
        y,e=[column(block(n,k)) for n in ('Y','E')]
        hr={81+i:z for i,z in mv(C,e).items()}
        for j in range(3):
            p,q=mv(J,seg(y,j,9)),mv(N,seg(e,j,6))
            for i in p.keys()|q.keys():
                if z:=add(p.get(i),q.get(i)):hr[27*j+i]=z
        rr={**column(block('low',k)),**{11+i:z for i,z in mv(L,hr).items()}}
        for i,z in rr.items():mat[(i,k)]=z
    out={}
    for i in range(56):
        es={k:mat[i,k] for k in range(17) if (i,k) in mat}
        if es:
            assert len(set(a for a,b in es.values()))==1
            for k,(deg,z) in es.items():out[i,k]=z.as_expr()
    return out

def certify():
    import flint as fl
    ctx=fl.fmpz_mpoly_ctx.get(['h','u'])
    hh,uu=ctx.gens()
    # Clear each row by a common spectral denominator and a positive integer.
    raw={ij:F.from_expr(t) for ij,t in build().items()}
    allowed=[w.numer for w in (h,h-1,u,u-1,1+h*(u-1))]
    for den0 in {t.denom for t in raw.values()}:
        den=den0
        for t in allowed:
            while not den%t:den=den//t
        assert den.is_ground
    A={}
    for i in sorted({i for i,j in raw}):
        row={j:t for (k,j),t in raw.items() if k==i}
        den=F.one.denom
        for t in row.values():den=den.lcm(t.denom)
        polys={j:t.numer*(den//t.denom) for j,t in row.items()}
        mult=int(s.ilcm(1,1,*[int(c.denominator) for t in polys.values() for c in t.values()]))
        for j,t in polys.items():A[i,j]=ctx.from_dict({m:int(c) for m,c in (t*mult).items()})
    # Fraction-free determinant. Every division is verified exact.
    def det(rows,cols):
        n=len(rows); M=[[A.get((i,j),ctx.constant(0)) for j in cols] for i in rows]
        prev=ctx.constant(1); sign=1
        for k in range(n-1):
            if not M[k][k]:
                idx=next(i for i in range(k+1,n) if M[i][k])
                M[k],M[idx]=M[idx],M[k];sign=-sign
            pivot=M[k][k]
            for i in range(k+1,n):
                for j in range(k+1,n):
                    d=M[i][j]*pivot-M[i][k]*M[k][j]
                    assert not d%prev
                    M[i][j]=d//prev
            prev=pivot
        z=sign*M[-1][-1]; assert z
        for factor in (hh,hh-1,uu,uu-1,1+hh*(uu-1)):
            while not z%factor: z=z//factor
        return z//z.content()
    ordinary=det(*ORDINARY)
    assert not ordinary%(hh*uu+1)
    poly=ordinary//(hh*uu+1)
    # In the ordered chamber let x=d1/d0-1>0 and y=d2/d1-1>0.
    # Reuse the polynomial generators as x,y in the transformed numerator.
    x,y=hh,uu
    hd=int(poly.degrees()[0]); pos=ctx.constant(0)
    for (i,j),c in poly.to_dict().items():
        pos+=c*(-x)**i*((1+x)*y)**(hd-i)*(1+y)**j
    cs=list(pos.to_dict().values())
    assert min(cs)>0 or max(cs)<0
    print('ordinary residual bidegree',tuple(map(int,poly.degrees())),'chamber numerator',len(cs),'coefficients; abs min/max',min(map(abs,cs)),max(map(abs,cs)))
    other=det(*PROGRESSION)
    d=int(other.degrees()[0]); t=fl.fmpz_poly([0,1])
    w=sum((int(c)*(-1)**int(i)*t**int(d-i+j) for (i,j),c in other.to_dict().items()),fl.fmpz_poly([]))
    assert w
    for term in (t,t-1,t+1):
        while not w%term:w=w//term
    w=w//w.content();shift=w(t+1);cs=list(shift.coeffs())
    assert all(c>0 for c in cs) or all(c<0 for c in cs)
    print('progression residual degree',w.degree(),'coefficients at u=1+y:',list(map(int,cs)))
    print('At every ordered positive simple spectrum, a 14-row Jacobian minor is nonzero.')

ORDINARY=[[17, 46, 10, 32, 22, 11, 36, 55, 52, 47, 18, 44, 39, 29], [1, 4, 7, 11, 0, 10, 2, 3, 12, 16, 5, 15, 14, 8]]
PROGRESSION=[[0, 3, 6, 11, 14, 17, 22, 25, 28, 36, 39, 44, 45, 48], [0, 1, 2, 3, 4, 5, 6, 7, 10, 11, 12, 13, 15, 16]]
if __name__=='__main__':certify()
