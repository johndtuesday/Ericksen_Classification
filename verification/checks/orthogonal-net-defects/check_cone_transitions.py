"""Check the cyclic chart change and sparse stratum using the paper's nine brackets."""
import sympy as sym

from check_proof_transitions import equal

p, r, q, u, s, v, a, b, c = state = sym.symbols("p r q u s v a b c")
X, Y, Z = u+v, r+s, p+q
L = (p-2*q)*X+3*q*v
M = -3*r*v+3*v*Y-X*Y
N = 3*p*r-Z*Y
cubic = Z*a+X*b+Y*c+(p-2*q)*Y*X+3*q*s*v
auxiliary = sym.symbols("d1a d1b d1c d2a d2b d2c d3a d3b d3c")
field = [
    [v*Z, -u*Y, c+L, -u**2+r*s, a+M, v**2+p*q, *auxiliary[0:3]],
    [b+N, r**2-u*v, -s*Z, r*X, -s**2+p*q, a, *auxiliary[3:6]],
    [-p**2-u*v, b, q**2-r*s, c, q*Y, -p*X, *auxiliary[6:9]],
]


def diff(fields, i, poly, coordinates=state):
    return sym.expand(sum(rate*sym.diff(poly, coord)
                          for coord, rate in zip(coordinates, fields[i])))


def residual(i, j, coefficient_i, coefficient_j, coordinate_index):
    left = diff(field, i, field[j][coordinate_index])
    right = diff(field, j, field[i][coordinate_index])
    return left-right-coefficient_i*field[i][coordinate_index]-coefficient_j*field[j][coordinate_index]


def check_cyclic():
    parameter = sym.symbols("t", nonzero=True)
    A = (parameter-1/parameter)/2
    B = (parameter+1/parameter)/2
    new_A, new_B = sym.I*B/A, sym.I/A
    rho = A**2
    equal(new_A**2, -(rho+1)/rho)
    equal(new_B**2, 1-(rho+1)/rho)
    transformed = (
        A*u, q/new_B, A*v, B*s/new_A, p/new_B, B*r/new_A,
        B*b/(new_A*new_B), A*(c+L)/new_B, A*B*(a+M)/new_A,
    )
    mapping = dict(zip(state, transformed))
    directions = ((1, B/new_A), (2, 1/new_B), (0, A))
    for index, (old_direction, multiplier) in enumerate(directions):
        for entry in range(6):
            actual = multiplier*diff(field, old_direction, transformed[entry])
            expected = field[index][entry].xreplace(mapping)
            equal(actual, expected)
    print("PASS: cyclic relabeling and re-normalization preserve the 18 bending equations")


def check_sparse():
    selected = [
        *((0, 1, s, v, j) for j in (0, 2, 4, 5)),
        *((1, 2, p, r, j) for j in (0, 1, 5)),
        *((2, 0, u, q, j) for j in (2, 3)),
    ]
    solution, = sym.solve([residual(*arguments) for arguments in selected], auxiliary, dict=True)
    assert set(solution) == set(auxiliary)
    for i, row in enumerate(field):
        for j, value in enumerate(row):
            field[i][j] = value.subs(solution)
    equal(residual(1, 2, p, r, 3), -2*cubic)
    slice_map = {p: 0, q: 0, u: -v, s: -r}
    for i, expected in enumerate((2*a*c-b*r**2-6*c*r*v, 2*a*b+c*v**2)):
        equal(diff(field, i, cubic).subs(slice_map), expected)
    for arguments, expected in (
        ((0, 1, s, v, 6), -2*(4*a*a-12*a*r*v+11*r*r*v*v)),
        ((1, 2, p, r, 7), 2*(-2*a*r*v-4*b*b+3*r*r*v*v-2*v**4)),
        ((2, 0, u, q, 8), 2*(-2*a*r*v-4*c*c+3*r*r*v*v+2*r**4)),
    ):
        equal(residual(*arguments).subs(slice_map), expected)
    sparse = {q: 0, s: 0, a: 0, c: 0, u: -v}
    for i in (1, 2):
        for equation in (q, s, a, c, X):
            equal(diff(field, i, equation).subs(sparse))
    m = sym.symbols("m")
    # The reduced vector fields act on p,r,m,v with m=b+pr.
    sparse_fields = []
    for i, expected in (
        (1, (m+p*r, r*r+v*v, 4*r*m+2*p*v*v, 0)),
        (2, (-p*p+v*v, m-p*r, -4*p*m-2*r*v*v, 0)),
    ):
        actual = tuple(diff(field, i, entry).subs(sparse).subs(b, m-p*r)
                       for entry in (p, r, b+p*r, v))
        for entry, target in zip(actual, expected):
            equal(entry, target)
        sparse_fields.append(actual)
    coordinates = (p, r, m, v)

    def deriv(j, expression):
        return diff(sparse_fields, j, expression, coordinates)

    D = 2*m*m+2*(p*p-r*r)*v*v+v**4
    equal(deriv(0, deriv(1, m))-deriv(1, deriv(0, m))-p*deriv(0, m)-r*deriv(1, m), -4*D)
    equal(deriv(0, deriv(0, D)).subs({p: 0, r: 0}), 28*m*m*v*v-4*v**6)
    equal((28*m*m*v*v-4*v**6).subs(m*m, -v**4/2), -18*v**6)
    print("PASS: selected commutators, slice residuals, sparse invariance, and sparse obstruction")


if __name__ == "__main__":
    check_cyclic()
    check_sparse()
