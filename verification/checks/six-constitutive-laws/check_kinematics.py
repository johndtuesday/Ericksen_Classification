"""Exact checks on the conventions used in the kinematics and six-energy tables."""
import sympy as sp


def main():
    matrix = sp.Matrix(3, 3, sp.symbols("F0:9"))
    u, v = (sp.Matrix(sp.symbols(name)) for name in ("u0:3", "v0:3"))
    transformed_area = (matrix * u).cross(matrix * v)
    assert (transformed_area - matrix.cofactor_matrix() * u.cross(v)).applyfunc(
        sp.expand
    ) == sp.zeros(3, 1)
    print("Nanson identity: all three polynomial components vanish.")

    # In oriented Cartesian coordinates, the 3-form alpha wedge d(alpha)
    # has coefficient alpha dot curl(alpha). Independently vary the value
    # and first derivatives of both the one-form and its stretch multiplier.
    a = sp.Matrix(sp.symbols("a0:3"))
    derivatives = sp.Matrix(3, 3, sp.symbols("da0:9"))  # row = component
    scale = sp.symbols("ell", nonzero=True)
    grad_scale = sp.Matrix(sp.symbols("ell_x ell_y ell_z"))
    def curl_of(jac):
        return sp.Matrix([jac[2, 1] - jac[1, 2], jac[0, 2] - jac[2, 0],
                          jac[1, 0] - jac[0, 1]])
    scaled = (scale * a).dot(curl_of(scale * derivatives + a * grad_scale.T))
    assert sp.expand(scaled - scale**2 * a.dot(curl_of(derivatives))) == 0
    print("Principal twist: all scale-derivative terms cancel in the pulled-back three-form.")

    s, t = sp.symbols("s t", real=True)
    A, D = (s**2 - t**2) / 2, s * t
    z = s + sp.I * t
    energies = (s, t, A, D, sp.re(z**3) / 6, sp.im(z**3) / 6)
    # Column order g+, g-, a, b, c for half of the elastic force.
    table = (
        (1, 0, 0, 0, 0), (0, -1, 0, 0, 0), (s, t, 1, 0, 1),
        (t, -s, 0, 1, 0), (A, D, s, -t, s), (D, -A, t, s, t),
    )
    for energy, expected in zip(energies, table, strict=True):
        actual = (energy.diff(s), -energy.diff(t), energy.diff(s, 2),
                  energy.diff(s, t), -energy.diff(t, 2))
        assert all(sp.expand(a - b) == 0 for a, b in zip(actual, expected, strict=True))
    print("Six stress pairs and six force rows: all coefficients agree by exact differentiation.")


if __name__ == "__main__":
    main()
