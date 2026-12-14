"""Koszul checks for the four adapted frames and all labeled cylinder rays."""
from itertools import combinations, product
import sympy as s

I=range(3)
def curvature(C,k,g):
    inv=g.inv()
    def b(i,j,n):
        return C.get((i,j,n),0)-C.get((j,i,n),0)+int(j==n)*k[i]-int(i==n)*k[j]
    G={(i,j,l):s.factor(sum(inv[l,m]*sum(g[m,n]*b(i,j,n)-g[n,i]*b(j,m,n)
                       +g[n,j]*b(m,i,n) for n in I) for m in I)/2)
       for i,j,l in product(I,repeat=3)}
    return {(i,j,t,l):s.factor(k[i]*G[j,t,l]-k[j]*G[i,t,l]+sum(
       G[j,t,n]*G[i,n,l]-G[i,t,n]*G[j,n,l]-b(i,j,n)*G[n,t,l] for n in I))
       for i,j,t,l in product(I,repeat=4)}

def check():
    a,b,c,d=s.symbols('a b c d');p,q=s.symbols('p q');eye=s.eye(3)
    # M = I + ad_n |_W in the abelian-plane calculation.
    C={(0,1,1):a-1,(0,1,2):c,(0,2,1):b,(0,2,2):d-1}
    R=curvature(C,[1,0,0],eye)
    M=s.Matrix([[a,b],[c,d]]); S=(M+M.T)/2; K=M-S
    N=S*S-S+S*K-K*S
    assert s.expand(R[1,2,2,1]+S.det())==0
    for i,j in product(range(2),repeat=2):
        assert s.expand(R[0,j+1,0,i+1]-N[i,j])==0
    null=s.Matrix([[0,1,0],[1,0,0],[0,0,1]])
    R=curvature(C,[1,0,0],null)
    vals={s.factor(t) for t in R.values()}
    assert vals=={s.factor(t) for t in (0,3*c*c/4,-3*c*c/4,c*c/4,-c*c/4,
        c*(2*d-1)/2,-c*(2*d-1)/2,d*d-a*d+b*c-d,-(d*d-a*d+b*c-d))}
    A,B,D=s.symbols('A B D'); C={(0,1,2):A,(0,2,2):B,(1,2,2):D}
    R=curvature(C,[p,q,0],eye); assert s.expand(R[0,1,1,0]+3*A*A/4)==0
    E=s.Matrix([B,D]);k=s.Matrix([p,q]); N=E*E.T-k*k.T+(E.dot(k)+k.dot(k))*s.eye(2)
    for i,j in product(range(2),repeat=2):
        assert s.expand(R[i,2,2,j].subs(A,0)+N[i,j])==0
    R=curvature(C,[p,q,0],s.Matrix([[0,0,1],[0,1,0],[1,0,0]]))
    assert any(s.expand(absign*v-(D+2*q)**2/4)==0 for absign in (1,-1) for v in R.values())
    assert s.Matrix([[-s.Rational(2,3),-s.Rational(1,2)],[s.Rational(13,9),s.Rational(5,4)]]).det()==-s.Rational(1,9)
    print('Four adapted flatness formulas and the mixed-null determinant verified.')
    from raw_coframe import raw_equations,x,y,d as Dspec
    equations=raw_equations(Dspec,full=True)
    ksym=s.symbols('k:3')
    for idx in I:
        cov=list(ksym);cov[idx]=0
        def B0(i,j,t):return cov[i]*int(j==t and t!=idx)-cov[j]*int(i==t and t!=idx)
        xs=[B0(i,j,t) for i,j in combinations(I,2) for t in I]
        sub={**dict(zip(x,xs)),**{v:cov[i//9]*xs[i%9] for i,v in enumerate(y)}}
        assert all(s.cancel(eq.xreplace(sub))==0 for eq in equations)
    print('All 171 raw Jacobi, curvature and pressure components vanish on each of the three cylinder families at symbolic stretches.')
if __name__=='__main__':check()
