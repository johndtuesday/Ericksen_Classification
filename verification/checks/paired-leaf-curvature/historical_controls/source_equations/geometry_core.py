"""Source-derived common-homothety two-axis principal-frame system.

Source: Original Step 32 S2/S3/S4 and Step 45.1 (original copies bundled).
All formulas are for actual g/c *own* Euclidean principal frames.
This is the KINEMATIC system: universal pressure curls are NOT assumed.
"""
import sympy as sp
r = sp.symbols('r1:4', nonzero=True)
a = sp.symbols('a1:4')
z = sp.symbols('z1:4')
V = sp.symbols('V1:4', nonzero=True)
state = (*a, *z, *V)
K = {}
for i,j in ((0,1),(0,2),(1,2)):
    k=3-i-j
    eps=sp.LeviCivita(i,j,k)
    K[i,j] = (z[k]-r[j]*a[k])/(eps*(r[i]-r[j])*V[j])
    K[j,i] = (z[k]-r[i]*a[k])/(eps*(r[i]-r[j])*V[i])
Da, Dz, DV = sp.zeros(3,3), sp.zeros(3,3), sp.zeros(3,3)
for i in range(3):
    for j in range(3):
        if i==j:
            Da[i,j] = -sum(K[k,i]*a[k] for k in range(3) if k!=i)
            Dz[i,j] = -sum(K[k,i]*r[k]/r[i]*z[k] for k in range(3) if k!=i)
            DV[i,j] = -1-sum(K[k,i]*V[k] for k in range(3) if k!=i)
        else:
            Da[i,j] = K[j,i]*a[i]
            Dz[i,j] = K[j,i]*z[i]
            DV[i,j] = K[i,j]*V[j]
F = [[*Da[i,:],*Dz[i,:],*DV[i,:]] for i in range(3)]
def e(i,expr):
    """Formal directional derivative along principal field e_i=F[i]."""
    return sum(sp.diff(expr,state[k])*F[i][k] for k in range(9))

def gamma(i,j):
    """Principal-volume 1-form gamma_j evaluated on e_i."""
    return K[i,j] if i!=j else -sum(K[i,k] for k in range(3) if k!=i)

def dgamma(i,j,k):
    """(d gamma_k)(e_i,e_j); commutator fixed by physical coframe."""
    return e(i,gamma(j,k))-e(j,gamma(i,k)) \
           -K[j,i]*gamma(i,k)+K[i,j]*gamma(j,k)

def Gamma(i,j,l,b):
    """Gamma^l_ij for h_b=diag(1/b_i) in source orthonormal frame."""
    if i==j:
        return -(b[l]/b[i])*K[l,i] if l!=i else sp.S.Zero
    return K[j,i] if l==i else sp.S.Zero

def curvature(i,j,k,l,b):
    """R^l_{kij} of h_b on e-frame, using the actual noncommuting e_i."""
    g=lambda x,y,z:Gamma(x,y,z,b)
    result=e(i,g(j,k,l))-e(j,g(i,k,l))
    result+=sum(g(j,k,m)*g(i,m,l)-g(i,k,m)*g(j,m,l) for m in range(3))
    result-=K[j,i]*g(i,k,l)-K[i,j]*g(j,k,l)
    return result

Y=[a[1]*z[2]-a[2]*z[1],a[2]*z[0]-a[0]*z[2],a[0]*z[1]-a[1]*z[0]]
p=sum(a[i]*z[i] for i in range(3))
q=sum(r[i]*a[i]*z[i] for i in range(3))
J0=sum(a[i]**2 for i in range(3))
J1=sum(r[i]*a[i]**2+2*a[i]*z[i] for i in range(3))
J2=sum(z[i]**2+2*r[i]*a[i]*z[i] for i in range(3))
J3=sum(r[i]*z[i]**2 for i in range(3))
control={r[0]:sp.Integer(2),r[1]:sp.Integer(1),r[2]:sp.Rational(1,2),
         a[0]:1,a[1]:2,a[2]:3,z[0]:2,z[1]:-1,z[2]:4,V[0]:1,V[1]:1,V[2]:1}
