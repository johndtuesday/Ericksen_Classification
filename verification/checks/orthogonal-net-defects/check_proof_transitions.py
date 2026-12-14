"""Exact arithmetic checks of selected displayed transitions, not a classification solver."""

import sympy as sym


def equal(actual, expected=0):
    difference = sym.cancel(actual - expected)
    if difference != 0:
        raise AssertionError(difference)


def check_profile():
    z, f, T, m, n, c = sym.symbols("z f T m n c")
    S = m + 2*n*z
    D = m**2 + 10*m*n*z + 8*n**2*z**2
    x_gradient = {z: 2*f*z*T/S, f: z*T, T: c*z**2}

    def dx(expression):
        return sum(sym.diff(expression, coordinate)*rate
                   for coordinate, rate in x_gradient.items())

    zx = dx(z)
    curvature = (dx(zx)/(2*z) - 3*(zx/z)**2/4 - dx(f)*zx/(4*f*z))/f
    expected = c*z**2/S - z*T**2*D/(2*f*S**3)
    numerator, _ = sym.fraction(sym.cancel(curvature - expected))
    equal(sym.rem(numerator, f**2 - z*(m+n*z), f))
    equal(dx(T**2)/zx, c*z*S/f)
    # Check the surviving profiles in the rational identity (B6).
    for m0, n0, R in [(m, 0, 2*c*z/3), (0, n, c*z)]:
        equal(sym.diff(R, z)
              + (S*R/(2*z*(m+n*z)) - c*S/(m+n*z)).subs({m: m0, n: n0}))
    assert sym.discriminant(D, z) == 68*m**2*n**2
    for location in (0, -m/n, -m/(2*n)):
        assert D.subs(z, location) != 0
    print("PASS: one-variable curvature, transport, rational identity and pole locations")


def check_screw_quotient():
    t, x, radius = sym.symbols("t x r", positive=True)
    omega, pitch = sym.symbols("omega tau", real=True, nonzero=True)
    speed = sym.sqrt(omega**2*radius**2 + pitch**2)
    angular = omega**2*radius**2/speed**2
    equal(sym.diff(speed, radius, 2), omega**2*pitch**2/speed**3)
    equal(sym.diff(angular, radius)*sym.diff(speed, radius)/(2*angular),
          omega**2*pitch**2/speed**3)

    u, v = (sym.Function(name)(t, x) for name in ("u", "v"))

    def normalized_hessian(weight_t, weight_x):
        coords = (t, x)
        speed = sym.exp(v)
        g = (weight_t*sym.exp(2*u), weight_x*sym.exp(-2*(u+v)))
        entries = {}
        for i, j in ((0, 0), (0, 1), (1, 1)):
            hessian = sym.diff(speed, coords[i], coords[j])
            for k in (0, 1):
                christoffel = (
                    int(i == k)*sym.diff(g[i], coords[j])
                    + int(j == k)*sym.diff(g[j], coords[i])
                    - int(i == j)*sym.diff(g[i], coords[k])
                )/(2*g[k])
                hessian -= christoffel*sym.diff(speed, coords[k])
            entries[i, j] = hessian/g[i] if i == j else hessian
        return entries

    d0, d1 = sym.symbols("d0 d1", positive=True)
    source, second = normalized_hessian(1, 1), normalized_hessian(d0, d1)
    equal((d0*second[0, 0] - source[0, 0])/sym.exp(2*u+3*v),
          (d0/d1-1)*sym.diff(u, x)*sym.diff(v, x))
    equal((d1*second[1, 1] - source[1, 1])*sym.exp(2*u-v),
          (1-d1/d0)*sym.diff(u+v, t)*sym.diff(v, t))
    equal(source[0, 1]/sym.exp(v),
          sym.diff(v, t, x) - sym.diff(u, x)*sym.diff(v, t)
          + (sym.diff(u, t)+2*sym.diff(v, t))*sym.diff(v, x))

    X, Y = sym.symbols("X Y")
    ux_t = -2*X*(X+1) + X*(X-Y-1)
    ut_x = 2*Y*(Y-1) + (Y-1)*(X-Y-1)
    equal(ux_t - ut_x, -((X+Y-1)**2 + 4*X))
    equal(ux_t - ut_x, -((X+Y+1)**2 - 4*Y))
    print("PASS: screw Hessians under both rulers and mixed derivative compatibility")



def check_pole_variations():
    t, x, z, d = sym.symbols("t x z d", real=True)
    coordinates = (x, z)
    metric = sym.Matrix([[0, 1], [1, 0]])
    w = sym.Function("w")(t, x, z)
    dw = sym.Matrix([sym.diff(w, coordinate) for coordinate in coordinates])
    gradient = metric.inv()*dw
    W = sym.hessian(w, coordinates)
    B = metric.inv()*W
    V = x*gradient-w*sym.Matrix([0, 1])+sym.Matrix([d, 0])
    DV = V.jacobian(coordinates)
    material = B.diff(t)+B.diff(x)*V[0]+B.diff(z)*V[1]+B*DV-DV*B
    chi = sym.diff(w, t)+(V.T*dw)[0]-x*(gradient.T*dw)[0]/2
    difference = metric*(material+x*B**2)-sym.hessian(chi, coordinates)-sym.diff(w, z)*W
    for entry in difference:
        equal(entry)

    xi = z/x
    Mxx, Mxz, Mzz = (sym.Function(name)(xi) for name in ("Mxx", "Mxz", "Mzz"))
    # Half the standard second-derivative expression for the lowered curvature.
    first_gauss = sym.diff(Mxz, x, z) - (sym.diff(Mxx, z, 2) + sym.diff(Mzz, x, 2))/2
    derivative_combination = sym.diff(
        x*(sym.diff(Mxx, z)+2*xi*sym.diff(Mxz, z)+xi**2*sym.diff(Mzz, z)), z
    )/x
    equal(first_gauss, -derivative_combination/2)
    print("PASS: Lorentzian Hessian material variation and homothety Gauss variation")


def check_cylinder_and_nonflat_control():
    A, K, M, E = sym.symbols("A K M E", real=True)
    gradient = sym.Matrix([[A, 0, 0], [A*K, A*M, 0], [0, 0, E]])
    left_stretch = gradient*gradient.T
    equal(gradient.det(), A**2*M*E)
    equal(left_stretch[0, 1], A**2*K)
    equal(left_stretch.inv()[0, 1], -K/(A**2*M**2))
    for signed_k in (1, -1):
        example = left_stretch.subs({A: 1, M: 2, E: sym.Rational(1, 2), K: signed_k})
        assert set(example.eigenvals()) == {sym.Rational(1, 4), 3-sym.sqrt(5), 3+sym.sqrt(5)}

    t, x, y = sym.symbols("t x y", positive=True)
    A2 = sym.sqrt(1+t)*y/x
    B2 = sym.sqrt(1+t)*x/(2*y)
    N = 1/sym.sqrt(A2*B2)
    p, q = 1/y**2, 1/x**2
    flow = lambda f: sym.diff(f, t) + sym.diff(f, x)/y + sym.diff(f, y)/x
    logA, logB = sym.log(A2)/2, sym.log(B2)/2
    Kx = -(sym.diff(sym.diff(logB, x)*sym.sqrt(B2/A2), x))/sym.sqrt(A2*B2)
    Ky = -(sym.diff(sym.diff(logA, y)*sym.sqrt(A2/B2), y))/sym.sqrt(A2*B2)
    equal(Kx)
    equal(Ky)
    residuals = []
    for d0, d1, d2 in ((1, 1, 1), (1, sym.Rational(1, 2), 2)):
        determinant = (
            flow(logA)*flow(logB)/(d0*N**2)
            - (d1*A2*p+d2*B2*q)**2/(4*d0*d1*d2*N**2*A2*B2)
        )
        residuals.append(Kx/d1 + Ky/d2 - determinant)
    expected = 9*(1+t)/(16*x**2*y**2) - 1/(32*(1+t))
    for residual in residuals:
        equal(residual, expected)
    assert expected.subs({t: 1, x: 1, y: 1}) != 0
    print("PASS: signed simple-spectrum F5 examples and the paired-Gauss nonflat control")


if __name__ == "__main__":
    check_profile()
    check_screw_quotient()
    check_pole_variations()
    check_cylinder_and_nonflat_control()
