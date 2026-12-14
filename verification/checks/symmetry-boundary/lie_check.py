"""Independent left-invariant Koszul and closure checks, with no coframe circuit input."""
from itertools import product
import sympy as s
I=range(3)
def brackets(pairs):
    B=s.MutableDenseNDimArray.zeros(3,3,3)
    for (i,j),v in pairs.items():
        for k,z in enumerate(v):B[i,j,k]=z;B[j,i,k]=-z
    return B
def curvature(B,g):
    G=s.MutableDenseNDimArray.zeros(3,3,3)
    for i,j,k in product(I,repeat=3):
        G[i,j,k]=s.cancel((g[k]*B[i,j,k]-g[i]*B[j,k,i]+g[j]*B[k,i,j])/(2*g[k]))
    def R(i,j,k,l):
        return s.expand(sum(G[j,k,m]*G[i,m,l]-G[i,k,m]*G[j,m,l]-B[i,j,m]*G[m,k,l] for m in I))
    return R
def check():
    A,B,C=s.symbols('A B C')
    bracket=brackets({(0,1):[0,0,A],(0,2):[0,0,B],(1,2):[0,0,C]})
    R=curvature(bracket,[1]*3)
    assert s.cancel(R(0,1,1,0)+3*A*A/4)==0
    assert R(0,2,2,0).subs(A,0)==-B*B and R(1,2,2,1).subs(A,0)==-C*C
    print("Non-null one-dimensional commutator: the three flatness tests agree.")
    a,b,c,d=s.symbols('a b c d')
    L=s.Matrix([[a,b],[c,d]])
    S=(L+L.T)/2;K=(L-L.T)/2
    R=curvature(brackets({(0,2):[-a,-c,0],(1,2):[-b,-d,0]}),[1]*3)
    assert s.expand(R(0,1,1,0)+S.det())==0
    shear=s.Matrix(2,2,lambda l,j:R(2,j,2,l))
    assert (shear-(S*S+S*K-K*S)).applyfunc(s.expand)==s.zeros(2)
    print("Nondegenerate abelian ideal: sectional and normal curvature formulas agree.")
    beta=s.sqrt(-5); z=s.Matrix([2,beta,1])
    B=brackets({(0,1):z[2]*z,(0,2):-z[1]*z,(1,2):z[0]*z})
    for ruler in [[s.S.One]*3,[s.Rational(1,4),s.S.One,s.Integer(4)]]:
        R=curvature(B,ruler)
        assert all(R(*args)==0 for args in product(I,repeat=4))
    f0=s.Matrix([0,-z[0]*z[2],z[0]*z[1]]);f1=s.Matrix([z[1]*z[2],0,-z[0]*z[1]])
    assert s.Matrix.hstack(f0,f1).rank()==2
    assert all(s.expand(sum(f[k]*B[i,j,k] for k in I))==0 for f in (f0,f1) for i,j in product(I,repeat=2))
    print("162 constant-bracket curvature entries vanish for the two benchmark rulers; both force curls vanish.")
if __name__=='__main__':check()
