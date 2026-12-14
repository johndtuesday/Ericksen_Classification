"""Exact identities for the real orbit boundary note.

The compactness and continuation arguments are proved in the note. This
script checks the adapted translation coefficient, current scaling, and
a nonaffine cylinder control independently.
"""
import sympy as s


def zero(expression):
    reduced = s.cancel(expression)
    assert reduced == 0, reduced


tau = s.symbols("tau", positive=True)
ell = s.Function("ell")(tau)
f = s.Function("f")(tau)
g = s.Function("g")(tau)
d = 1+ell**2
R = 2/tau-2*ell*ell.diff(tau)/d
S = ell.diff(tau)+ell*R
curl = g.diff(tau)+g*R-ell*f.diff(tau)-f*S+(ell*f-g)/tau
combined = d/tau*s.diff(tau*(g-ell*f)/d,tau)
zero(curl-combined)
print("Translation: the quadratic pressure coefficient has the stated derivative form")

k=s.symbols("k",positive=True)
E,C=s.symbols("E C", real=True)
D=k+C/(k*tau**2)
A=E-k*tau**2-D
N2=s.cancel(A*D-1/k)
assert s.limit(N2/tau**2,tau,s.oo)==-k**2
coeff_N2=s.limit(N2+k**2*tau**2,tau,s.oo)
# Verify two signed Puiseux leading coefficients of N and N'.
for sign in (-1,1):
    N_approx=sign*s.I*k*tau+coeff_N2/(2*sign*s.I*k*tau)
    ell0=D.diff(tau)/N_approx.diff(tau)
    assert s.limit(tau**3*ell0,tau,s.oo)==-2*C/(sign*s.I*k**2)
    assert s.limit((tau*N_approx.diff(tau)-2*N_approx).diff(tau),tau,s.oo)==-sign*s.I*k
print("Both algebraic signs have a nonzero leading curl coefficient")

U,V,du,dv,Omega_g,Omega_c,dmax=s.symbols(
    "U V du dv Omega_g Omega_c dmax",positive=True)
beta=s.symbols("beta",positive=True)
gradient_bound=(dv/U+V*du/U**2).subs({
    du:2*Omega_g*s.sqrt(U),dv:2*Omega_c*s.sqrt(dmax*V)})
zero(s.simplify((s.sqrt(U)*gradient_bound).subs(V,beta*U)
     -2*(Omega_c*s.sqrt(dmax*beta)+Omega_g*beta)))
print("The speed-ratio derivative and the Hamiltonian lift have the claimed scale")

rho,theta,z=s.symbols("r theta z", real=True)
ar,az,kth,omega=s.symbols("a b k omega",positive=True)
d0,d1,d2=ar**2,ar**2*kth**2,az**2
gmetric=s.diag(1,rho**2,1)
cmetric=s.diag(d0,d1*rho**2,d2)
Y=s.Matrix([0,omega,1])
U_cyl=(Y.T*gmetric*Y)[0]
V_cyl=(Y.T*cmetric*Y)[0]
beta_cyl=V_cyl/U_cyl
zero(beta_cyl-d2-(d1-d2)*omega**2*rho**2/(1+omega**2*rho**2))
volume=s.sqrt((gmetric.inv()*cmetric).det())
zero(volume-ar**2*kth*az)
coords=(rho,theta,z)
for label in range(3):
    P=s.diag(*(int(j==label) for j in range(3)))
    # Divergence in the equal-coordinate basis. The unweighted source density
    # is r on the physical r>0 chart.
    fP=s.Matrix([
        sum(s.diff(rho*P[i,j],coords[i])/rho for i in range(3))
        -s.trace(P*gmetric.inv()*gmetric.diff(coords[j]))/2
        for j in range(3)])
    expected=(1,-1,0)[label]
    for value in fP-s.Matrix([expected/rho,0,0]):
        zero(value)
    zero((fP.T*Y)[0])
print("Cylinder: both conservative forces, zero longitudinal slopes, and spectral-limit blow-up")

n = s.Matrix(s.symbols("n0:3"))
w_g = s.Matrix(s.symbols("g0:3"))
w_c = s.Matrix(s.symbols("c0:3"))
stretches = s.diag(*s.symbols("sigma0:3"))
g_n=w_g.cross(n)
c_n=stretches*w_c.cross(stretches*n)
scaled_gradient=2*(beta*g_n-c_n)
scaled_Z=-n.cross(scaled_gradient)
zero(n.dot(scaled_Z))
zero(scaled_gradient.dot(scaled_Z))
zero(-2*g_n.dot(scaled_Z)+4*g_n.dot(n.cross(c_n)))
print("The normalized semialgebraic boundary test equals the signed radial speed derivative")
