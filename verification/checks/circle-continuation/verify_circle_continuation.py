"""Exact local controls used in the closed-circle continuation proof."""
import sympy as s

x, z = s.symbols("x z", real=True)
a, t = s.symbols("a t", real=True)
R = s.sqrt(x**2+z**2)
normal = s.Matrix([x, z])/R
distance_hessian = s.hessian(R, (x, z))
assert (distance_hessian-(s.eye(2)-normal*normal.T)/R).applyfunc(
    s.simplify) == s.zeros(2)
direction = s.Matrix([-z, x])
assert s.simplify(normal.dot(direction)) == 0
assert s.simplify(direction.dot(distance_hessian*direction)-R) == 0

eps, ell = s.symbols("eps ell", positive=True)
circle = eps*s.Matrix([s.cos(a+t/ell), s.sin(a+t/ell)])
zoomed = ell*(circle-circle.subs(t, 0))
assert s.simplify(zoomed.diff(t).subs(t, 0).dot(zoomed.diff(t).subs(t, 0))) == eps**2
assert s.simplify(zoomed.diff(t, 2).subs(t, 0).dot(
    zoomed.diff(t, 2).subs(t, 0))) == eps**2/ell**2

# Project the axial tangent orthogonally off a Euclidean screw at radius r.
r, omega, p = s.symbols("r omega p", positive=True)
Y = s.Matrix([0, omega*r, p])
axial = s.Matrix([0, 0, 1])
V = Y.dot(Y)
tangent = axial-Y*axial.dot(Y)/V
assert s.simplify(tangent.dot(Y)) == 0
assert s.factor(tangent.dot(tangent)) == (omega*r)**2/V
assert s.simplify(tangent.dot(tangent).subs(p, 0)) == 1
acceleration = s.Matrix([-omega**2*r, 0, 0])
assert s.simplify(acceleration.dot(Y)) == 0
assert acceleration.dot(acceleration) == omega**4*r**2

# Every point on the final circle lies in the forbidden positive-radius band.
h, d0, rstar = s.symbols("h d0 rstar", positive=True)
rc = rstar/2
eps0 = rstar/4
assert s.simplify(rc-eps0) == rstar/4
assert s.factor(h*(rstar**2-(rc+eps0)**2)) == 7*h*rstar**2/16
assert s.simplify((h*rstar**2-d0*p**2).subs(rstar, s.sqrt(d0*p**2/h))) == 0

print("Distance Hessian and strict transverse convexity verified.")
print("Circle zoom preserves its tangent and suppresses its acceleration.")
print("Angular screw quotient metric and acceleration verified.")
print("Positive off-axis band and strict pitch barrier verified.")
