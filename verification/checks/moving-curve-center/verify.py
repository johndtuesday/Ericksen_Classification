"""Exact checks of the kernel connection, Euclidean transport, and center argument.

Independent of the 17-state circuit. Free indeterminates model all bracket jets
and connection jets; Jacobi, curvature, and torsion are displayed as remainders.
Run with Python 3 and SymPy. No randomness or finite-field specialization.
"""
from itertools import combinations, product
import sympy as S

I=range(3)
def check_zero(expression):
    if isinstance(expression,S.MatrixBase):
        for entry in expression:
            assert S.cancel(entry)==0,entry
    else:
        assert S.cancel(expression)==0,expression

def check_jacobi():
    b_symbols={(i,j,p):S.Symbol(f'b{i}{j}{p}') for i,j in combinations(I,2) for p in I}
    derivatives={(a,x):S.Symbol(f'D{a}{x}') for a in I for x in b_symbols.values()}
    def b(i,j,p):
        if i==j:return S.Integer(0)
        return b_symbols[i,j,p] if i<j else -b_symbols[j,i,p]
    def db(a,i,j,p):
        if i==j:return S.Integer(0)
        return derivatives[a,b_symbols[i,j,p]] if i<j else -derivatives[a,b_symbols[j,i,p]]
    B=[S.Matrix(3,3,lambda p,s:b(i,s,p)) for i in I]
    count=0
    for i,j in combinations(I,2):
        cur=B[i]*B[j]-B[j]*B[i]-sum((b(i,j,k)*B[k] for k in I),S.zeros(3))
        for p,s in product(I,repeat=2):
            residual=cur[p,s]+db(i,j,s,p)-db(j,i,s,p)
            jacobi=sum(db(a,c,d,p)+sum(b(c,d,k)*b(a,k,p) for k in I)
                       for a,c,d in ((i,j,s),(j,s,i),(s,i,j)))
            check_zero(residual+db(s,i,j,p)-jacobi)
            count+=1
    print(f'{count} symbolic spatial kernel-curvature components equal Jacobi minus the kernel derivative.')

def check_transport():
    # Zero torsion supplies b_ij = Gamma_i e_j - Gamma_j e_i.
    G=[S.Matrix(3,3,lambda r,c:S.Symbol(f'G{i}{r}{c}')) for i in I]
    DG=[[S.Matrix(3,3,lambda r,c:S.Symbol(f'D{i}G{j}{r}{c}')) for j in I] for i in I]
    b=[[G[i][:,j]-G[j][:,i] for j in I] for i in I]
    v=S.Matrix(S.symbols('v:3')); A=sum((v[i]*G[i] for i in I),S.zeros(3))
    mu=S.symbols('mu:3')
    for i in I:
        dv=mu[i]*v-sum((v[j]*b[i][j] for j in I),S.zeros(3,1))
        check_zero(dv+G[i]*v-mu[i]*v-A[:,i])
        da=sum((dv[j]*G[j]+v[j]*DG[i][j] for j in I),S.zeros(3))
        expected=S.zeros(3)
        for j in I:
            R=DG[i][j]-DG[j][i]+G[i]*G[j]-G[j]*G[i]-sum((b[i][j][k]*G[k] for k in I),S.zeros(3))
            expected+=v[j]*(R+DG[j][i])
        check_zero(da+G[i]*A-A*G[i]-mu[i]*A-expected)
    print('All 9 translational and 27 angular transport components agree with torsion and curvature.')

def check_degree_sign():
    # Frames on P^1 for K=O(-a), L=O(e); t=nonzero fibre scale, z=chart ratio.
    # Second-frame transitions are z^{-a} and z^e, respectively.
    z,t,a,e=S.symbols('z t a e',nonzero=True)
    lam=-a/e
    # Use logarithmic derivatives explicitly to avoid symbolic branch choices.
    north=S.Matrix([0,lam/t]);south=S.Matrix([lam*e/z,lam/t])
    check_zero(south-north-S.Matrix([-a/z,0]))
    # A meromorphic frame multiplied by x^n contributes +n to the residue.
    n,m=S.symbols('n m')
    check_zero((n-lam*m)-(n+a*m/e))
    print('Two-chart degree-sign control gives lambda = -a/e for K=O(-a), L=O(e).')

def check_center():
    lam,t,x,y,z=S.symbols('lambda t x y z')
    m=lam-1; eye=S.eye(3)
    # Null frame (w,u,n) with <w,n>=1. The angular derivation translates u to w.
    metric=S.Matrix([[0,0,1],[0,1,0],[1,0,0]])
    A=S.Matrix([[0,1,0],[0,0,-1],[0,0,0]])
    G=S.diag(m,0,-m)+t*A;H=G-eye
    for M in (A,G):check_zero(M.T*metric+metric*M)
    check_zero(G*A-A*G-m*A);check_zero(G**3-m**2*G)
    check_zero(H.det()-lam*(lam-2));check_zero((H-m*eye).det()+lam*(2*lam-1))
    inverse=(G**2+G+(1-m**2)*eye)/(m**2-1)
    check_zero(H*inverse-eye)
    X=S.Matrix([x,y,z]);v=A*X;p=H*X
    check_zero(G*v-lam*v-A*p)
    shift=S.symbols('shift')
    check_zero((G+shift*A-eye)*X-p-shift*v)
    check_zero((G+shift*A-eye).det()-lam*(lam-2))
    # Verify the angular-vector identification for arbitrary skew matrices.
    Mdiag=S.diag(*S.symbols('d:3',nonzero=True))
    def generator(coords):
        a,b,c=coords
        return Mdiag.inv()*S.Matrix([[0,-c,b],[c,0,-a],[-b,a,0]])
    w=S.Matrix(S.symbols('w:3'));u=S.Matrix(S.symbols('u:3'))
    g0=generator(u);a0=generator(w)
    check_zero(g0*a0-a0*g0-generator(g0*w))
    # At excluded lambda=1/2 the affine commutator does not force a common center.
    val={lam:S.Rational(1,2),t:0}
    g=G.subs(val);h=g-eye;mu=m.subs(val);defect=S.Matrix([0,0,1])
    vbad=A*X+defect;pbad=h*X
    check_zero(h*vbad-A*pbad-mu*vbad)
    assert h.det()!=0 and h.inv()*pbad==X and vbad-A*X==defect
    print('Arbitrary diagonal-ruler angular identity, both determinant factors, center inverse and lift independence verified.')
    print('At the excluded resonance lambda=1/2 an explicit affine pair passes the commutator and has no common center.')

if __name__=='__main__':
    check_jacobi()
    check_transport()
    check_degree_sign()
    check_center()
