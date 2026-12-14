"""Verify the bend used in the paper, working in orthonormal polar frames."""
from sympy import Matrix, Rational, diff, simplify, symbols

r = symbols("r", positive=True)
F = Matrix.diag(1 / r, r, 1)
B = F * F.T
assert simplify(F.det() - 1) == 0
assert simplify(B.trace() - B.inv().trace()) == 0
assert diff(B.trace(), r).subs(r, 1) == 0
assert diff(B.trace(), r, 2).subs(r, 1) == 8
print("Unit Jacobian; I1 = I2 = 1 + r^2 + r^(-2); critical layer at r = 1.")
force = simplify(diff(B[0, 0], r) + (B[0, 0] - B[1, 1]) / r)
pi = Rational(1, 2) * (1 / r**2 - r**2)
assert simplify(force + 1 / r**3 + r) == 0
assert simplify(force - diff(pi, r)) == 0
assert simplify(-B.trace() / 3 + (r**-2 + r**2 + 1) / 3) == 0
print("Compressible W = I1/2: hydrostatic mean is prescribed; radial residual = -r^(-3) - r.")
print("Incompressible W = I1/2: pi = (r^(-2) - r^2)/2 equilibrates the same placement.")
