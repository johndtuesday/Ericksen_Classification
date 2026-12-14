"""Exact identities for distinct squared stretches of product one. Python 3, SymPy."""
from itertools import combinations
import sympy as S

a,b=S.symbols('a b',positive=True)
ell=[a,b,1/(a*b)]
d=[u*u for u in ell]
def ck(x):
    assert S.factor(x)==0, x
def comp(i):
    return (i+1)%3,(i+2)%3
P=[(d[i]-d[comp(i)[0]])*(d[i]-d[comp(i)[1]]) for i in range(3)]
# Columns specify mixed-Hessian data whose only helicity is at label i.
V=S.zeros(3)
M=S.zeros(3)
for i in range(3):
    j,k=comp(i)
    V[j,i]=(d[j]-d[i])/ell[j]
    V[k,i]=-(d[k]-d[i])/ell[k]
    M[i,i]=ell[i]*(1/(d[i]-d[j])-1/(d[i]-d[k]))
    M[i,j]=ell[j]/(d[i]-d[j])
    M[i,k]=-ell[k]/(d[i]-d[k])
for entry in M*V+2*S.eye(3):
    ck(entry)
for target in (False,True):
    Q=S.zeros(3)
    for k in range(3):
        i,j=comp(k)
        Q[i,j]=Q[j,i]=ell[k] if target else 1/ell[k]
    # Q represents the full Laplacian, not half of it.
    expected=S.diag(*[-2*P[i]*(d[i] if target else 1) for i in range(3)])
    for entry in V.T*Q*V-expected:
        ck(entry)
print('PASS: Frobenius frame change and both diagonal Laplacian forms')
T=S.symbols('T0:3')
G=-sum(T[i]/P[i] for i in range(3))/2
C=-sum(d[i]*T[i]/P[i] for i in range(3))/2
for i,j in combinations(range(3),2):
    k=3-i-j
    ck(T[i]-T[j]-2*(d[i]-d[j])*(d[k]*G-C))
print('PASS: all three differences of the weighted twist squares')
# Independent log-determinant contraction, retaining all pure bends.
mixed=S.symbols('m0:3')
H=[S.zeros(3) for i in range(3)]
for i in range(3):
    j,k=comp(i)
    H[i][j,j],H[i][k,k]=S.symbols(f'u{i} v{i}')
    H[i][j,k]=H[i][k,j]=mixed[i]
def logdet_charge(L,rows):
    diag=S.diag(*[1/u for u in L])
    total=0
    for k in range(3):
        U=diag*S.Matrix(3,3,lambda i,j:rows[i][j,k])
        total+=S.trace(U*U)
    return total
for inverse in (False,True):
    rates=[1/u for u in ell] if inverse else ell
    rows=[S.Matrix(3,3,lambda j,k:-H[i][j,k]/(ell[i]*ell[j]*ell[k])) for i in range(3)] if inverse else H
    expected=2*sum((1/ell[i] if inverse else ell[i])*mixed[comp(i)[0]]*mixed[comp(i)[1]] for i in range(3))
    ck(logdet_charge(rates,rows)-expected)
print('PASS: forward and inverse log-determinant traces with all six bends')
r,z=S.symbols('r z',positive=True)
p=S.Function('p')(r,z)
D=lambda f:r*S.diff(f,r)
Z=lambda f:r*S.diff(f,z)
A,B=Z(p),D(p)
ck(B*(D(B)+Z(A))-A*A-D((B*B-A*A)/2)-Z(A*B))
w=S.Function('w')(r,z)
wr,wz=w.diff(r),w.diff(z)
ck(wr*(w.diff(r,2)+wr/r+w.diff(z,2))-wr**2/r-S.diff((wr**2-wz**2)/2,r)-S.diff(wr*wz,z))
print('PASS: pointwise pressure and displacement radial work divergences')
