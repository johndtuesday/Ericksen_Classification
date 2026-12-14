"""Exact algebraic checks for the screw blow-down and the axial sector."""
import sympy as s
a, b, m, ell, beta, h, A, D, L, d, t = s.symbols(
    "a b m ell beta h A D L d t", real=True
)
C = s.Matrix([
    [A-D*t**2, h+L*t**2, ell*t],
    [h+L*t**2, beta+D*t**2, m*t],
    [ell*t, m*t, d],
])
square_trace = s.Poly(s.trace(C*C), t)
assert s.expand(square_trace.nth(4) - 2*(D**2 + L**2)) == 0
assert s.expand(square_trace.nth(2).subs({D: 0, L: 0}) - 2*(ell**2+m**2)) == 0
print("PASS: positive quartic and quadratic coefficients in axial trace-square test")

r, p, kappa, pg, pc, eps = s.symbols("r p kappa pg pc eps", nonzero=True)
M = (pc-b*pg)
F = s.Matrix([[a, 0, 0], [kappa*a*p, kappa*a, 0], [0, eps*M/r, b]])
C = F.T*F
C0 = C.subs(eps, 0)
perturbation = C.diff(eps).subs(eps, 0)
inverse_perturbation = -C0.inv()*perturbation*C0.inv()
def div(v):
    return s.Matrix([
        s.diff(v[0,0],r)+(v[0,0]-v[1,1])/r,
        s.diff(v[0,1],r)+2*v[0,1]/r,
        s.diff(v[0,2],r)+v[0,2]/r,
    ]).applyfunc(s.simplify)
for tensor in [perturbation, inverse_perturbation]:
    assert s.simplify(s.trace(tensor)) == 0
    assert div(tensor) == s.zeros(3,1)
assert s.simplify(F.det().diff(eps)) == 0
print("PASS: linear pitch mismatch invisible to both trace and pressure tests")

z = s.symbols("z", real=True)
eta = s.Function("eta")(r,z)
F = s.Matrix([[a, 0, 0],
              [eps*kappa*a*r*eta.diff(r), kappa*a, eps*kappa*a*r*eta.diff(z)],
              [0, 0, b]])
C = F.T*F
C0 = C.subs(eps,0)
T = C.diff(eps).subs(eps,0)
Ti = -C0.inv()*T*C0.inv()
def angular_slope(tensor):
    return r * (tensor[0,1].diff(r)+2*tensor[0,1]/r+tensor[2,1].diff(z))
radial = eta.diff(r,2)+3*eta.diff(r)/r
axial = eta.diff(z,2)
assert s.simplify(angular_slope(T)/(r*r*kappa**2*a*a)-radial-axial) == 0
assert s.simplify(-angular_slope(Ti)/(r*r)-radial/(a*a)-axial/(b*b)) == 0
lam = s.symbols("lam", positive=True)
for monomial, weight in [(z,1),(1/r**2,-2),(z/r**2,-1)]:
    assert s.simplify(monomial.subs({r:lam*r,z:lam*z},simultaneous=True)
                      -lam**weight*monomial) == 0
print("PASS: diagonal cylinder angular slope linearization and phase weights")
