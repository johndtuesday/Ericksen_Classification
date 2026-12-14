"""Unrestricted principal-coframe prolongation. Requires SymPy."""
from itertools import combinations, product
import sympy as sp
from sympy.polys.matrices import DomainMatrix

axes = range(3)
pairs = list(combinations(axes, 2))
cyclic = [(0, 1, 2), (1, 2, 0), (2, 0, 1)]
x = sp.symbols("A0 A1 A2 B0 B1 B2 C0 C1 C2")
q = sp.symbols("q0:6")
t = sp.symbols("t0:2")
d = sp.symbols("d0:3")
y = sp.symbols("y0:27")
brackets = {(i, j): x[3*k:3*k+3] for k, (i, j) in enumerate(pairs)}


def bracket(i, j, k):
    if i == j:
        return 0
    return brackets[i, j][k] if i < j else -brackets[j, i][k]


def raw_equations(spectrum, full=False):
    """Koszul, R(e_i,e_j)e_k, Jacobi, and exterior derivatives of forces."""
    def deriv(i, expr):
        return sum(sp.diff(expr, v)*y[9*i+k] for k, v in enumerate(x))

    equations = [
        sum(deriv(i, bracket(j, k, l)) +
            sum(bracket(j, k, m)*bracket(i, m, l) for m in axes)
            for i, j, k in cyclic)
        for l in axes
    ]
    basis = [(0, 1, 1, 0), (0, 2, 2, 0), (1, 2, 2, 1),
             (0, 1, 2, 0), (0, 1, 2, 1), (0, 2, 1, 2)]
    if full:
        basis = list(product(axes, repeat=4))
    for w in [(1, 1, 1), spectrum]:
        g = {(i,j,k): sp.cancel((w[k]*bracket(i,j,k)-w[i]*bracket(j,k,i)
                                 +w[j]*bracket(k,i,j))/(2*w[k]))
             for i,j,k in product(axes, repeat=3)}
        for i,j,k,l in basis:
            equations.append(deriv(i,g[j,k,l])-deriv(j,g[i,k,l]) +
                             sum(g[j,k,m]*g[i,m,l]-g[i,k,m]*g[j,m,l]
                                 -bracket(i,j,m)*g[m,k,l] for m in axes))
    first = (-x[1]-x[5], -x[0], -x[3])
    second = (x[1], x[0]-x[8], -x[7])
    for force in [first, second]:
        for i,j in pairs:
            equations.append(deriv(i,force[j])-deriv(j,force[i]) -
                             sum(bracket(i,j,k)*force[k] for k in axes))
    return list(map(sp.expand, equations))


def inverse(matrix):
    return DomainMatrix.from_Matrix(matrix).to_field().inv().to_Matrix()


def det(matrix):
    domain_matrix = DomainMatrix.from_Matrix(matrix)
    return sp.factor(domain_matrix.domain.to_sympy(domain_matrix.det()))


def simplify(matrix):
    return matrix.applyfunc(sp.cancel)


def matrix_split(matrix, sample, expected_rank):
    """Select a constant-in-state minor. Verify the complementary kernel."""
    specialized = matrix.subs(sample)
    columns = list(specialized.rref()[1])
    rows = list(specialized[:,columns].T.rref()[1])
    assert len(columns) == expected_rank
    other_columns = [j for j in range(matrix.cols) if j not in columns]
    other_rows = [i for i in range(matrix.rows) if i not in rows]
    minor = matrix.extract(rows, columns)
    inv = inverse(minor)
    right = sp.zeros(matrix.cols, matrix.rows)
    rows_kernel = simplify(-inv*matrix.extract(rows, other_columns))
    null = sp.zeros(matrix.cols, len(other_columns))
    for i, j in enumerate(columns):
        for a, b in enumerate(rows):
            right[j,b] = inv[i,a]
        null[j,:] = rows_kernel[i,:]
    for a, j in enumerate(other_columns):
        null[j,a] = 1
    assert simplify(matrix*null) == sp.zeros(matrix.rows, null.cols)
    left = sp.eye(matrix.rows)[other_rows,:]*(sp.eye(matrix.rows)-matrix*right)
    left = simplify(left)
    assert simplify(left*matrix) == sp.zeros(left.rows, matrix.cols)
    return right, null, left, other_columns, det(minor), rows, columns


class StateSystem:
    def __init__(self, spectrum):
        raw = raw_equations(spectrum)
        self.A, rhs = sp.linear_eq_to_matrix(raw, y)
        sample = dict(zip(d, map(sp.Rational, ('1/4','1','4'))))
        a = matrix_split(self.A, sample, 21)
        self.P = simplify(a[0]*rhs)
        self.N = a[1]
        self.Y = self.P + self.N*sp.Matrix(q)
        self.T = sp.zeros(27, 18)
        self.R = sp.zeros(27, 1)
        derivative = self.P.jacobian(x)
        for n, (i,j) in enumerate(pairs):
            for k in range(9):
                row = 9*n+k
                self.T[row,6*j:6*j+6] = self.N[9*i+k,:]
                self.T[row,6*i:6*i+6] = -self.N[9*j+k,:]
                self.R[row] = (derivative[9*j+k,:]*self.Y[9*i:9*i+9,:]
                               -derivative[9*i+k,:]*self.Y[9*j:9*j+9,:])[0]
                self.R[row] -= sum(bracket(i,j,m)*self.Y[9*m+k] for m in axes)
        b = matrix_split(self.T, sample, 16)
        self.E = b[0]*self.R+b[1]*sp.Matrix(t)
        self.lower = b[2]*self.R
        self.H = sp.diag(self.T, self.T, self.T).col_join(sp.zeros(18,54))
        for n,(i,j) in enumerate(pairs):
            for l in range(6):
                self.H[81+6*n+l,18*i+6*j+l] = 1
                self.H[81+6*n+l,18*j+6*i+l] = -1
        # N, T and H depend only on the gap ratio. Verify before inversion.
        rho = sp.Symbol("rho")
        self.rho = rho
        onto_ratio = dict(zip(d, (rho+1,1,0)))
        from_ratio = (d[0]-d[1])/(d[1]-d[2])
        symbolic = spectrum == d
        if symbolic:
            Hr = simplify(self.H.subs(onto_ratio))
            assert simplify(Hr.subs(rho,from_ratio)-self.H) == sp.zeros(99,54)
            c_ratio = matrix_split(Hr,{rho:sp.Rational(1,4)},54)
            c = tuple(item.subs(rho,from_ratio) if isinstance(item,sp.MatrixBase)
                      else item for item in c_ratio)
        else:
            c = matrix_split(self.H, {}, 54)
        self.pivots = [a[4], b[4], c[4]]
        self.pivot_indices = [(r[5],r[6]) for r in (a,b,c)]
        self.q_slots, self.t_slots = a[3], b[3]
        self.third_left, self.third_right = c[2], c[0]
        self.Rx = self.R.jacobian(x)
        self.Rq = self.R.jacobian(q)

    def expressions(self, substitutions=None):
        """Residuals and fields. Substitute after differentiating the raw R."""
        def evaluate(matrix):
            if substitutions is None:
                return matrix.applyfunc(sp.expand)
            return matrix.subs(substitutions, simultaneous=True).applyfunc(sp.expand)

        Y, E = evaluate(self.Y), evaluate(self.E)
        Rx, Rq = evaluate(self.Rx), evaluate(self.Rq)
        pieces = [Rx*Y[9*i:9*i+9,:]+Rq*E[6*i:6*i+6,:] for i in axes]
        pieces.append(evaluate(sp.Matrix([
            sum(bracket(i,j,m)*E[6*m+l] for m in axes)
            for i,j in pairs for l in range(6)
        ])))
        rhs = sp.Matrix.vstack(*pieces)
        third = evaluate(self.third_left*rhs)
        W = self.third_right*rhs
        fields = [evaluate(sp.Matrix.vstack(Y[9*i:9*i+9,:], E[6*i:6*i+6,:],
                   sp.Matrix([W[18*i+j] for j in self.t_slots]))) for i in axes]
        return evaluate(self.lower), third, fields
