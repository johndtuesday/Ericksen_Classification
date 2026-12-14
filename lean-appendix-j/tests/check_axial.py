"""Reconstruct the two collision combinations from the registered E3 rows.

Run with the verification requirements installed, from a complete checkout.
The computation is over Q(a) with polynomial coefficients in the seven free
coordinates. It checks the coframe input to the Lean implication separately.
"""
from pathlib import Path
import json
import re
import sys

if not __debug__:
    raise RuntimeError("Run with assertions enabled")
sys.dont_write_bytecode = True
root = Path(__file__).resolve().parents[1]
folder = root / 'AppendixJ'
model = root.parent / 'verification/checks/cylinder-collision-E3'
sys.path.insert(0, str(model))

import progression as pg
from compute import K, A, R, one, zero, free, add, scale, evaluate, basis, solve
from verify import unpack

a = R(A)
P = lambda n: R(A**n)


class Reader:
    """Only the integer polynomial grammar used by AxialRows and AxialAxes."""
    def __init__(self, s):
        self.tokens = iter(re.findall(r'\.\w+|\w+|[^\s]', s))
        self.advance()

    def advance(self):
        self.current = next(self.tokens, None)

    def take(self, token):
        assert self.current == token, (self.current, token)
        self.advance()

    def integer(self):
        n = int(self.current)
        self.advance()
        return n

    def form(self):
        if self.current == '.h':
            self.advance()
            return a
        self.take('(')
        op = self.current
        self.advance()
        if op == '.c':
            x = R(self.integer())
        elif op == '.opp':
            x = -self.form()
        elif op == '.pow':
            self.take('.h')
            x = P(self.integer())
        elif op in ['.add', '.mul']:
            l, r = self.form(), self.form()
            x = l+r if op == '.add' else l*r
        else:
            raise ValueError(op)
        self.take(')')
        return x

    def terms(self, degree):
        self.take('[')
        out = {}
        while self.current != ']':
            self.take('(')
            key = self.integer()
            if degree is not None:
                powers = [(key//(64**k)) % 64 for k in reversed(range(7))]
                assert sum(powers) == degree and key < 64**7
                key = tuple(i for k, i in zip(powers, free) for _ in range(k))
            self.take(',')
            assert key not in out
            out[key] = self.form()
            self.take(')')
            if self.current != ']':
                self.take(',')
        self.take(']')
        return out

    def source(self):
        self.take('⟨')
        index = self.integer()
        self.take(',')
        factor = self.form()
        self.take(',')
        assert self.current in ('true', 'false')
        direct = self.current == 'true'
        self.advance()
        self.take(',')
        q = self.terms(2)
        self.take(',')
        c = self.terms(3)
        self.take(',')
        plane = self.form()
        self.take(',')
        axes = self.terms(None)
        self.take('⟩')
        assert self.current is None
        return index, (factor, direct, q, c, plane, axes)

    def weights(self):
        self.take('[')
        out = {}
        while self.current != ']':
            self.take('(')
            w = self.form()
            self.take(',')
            i = order[self.integer()]
            self.take(',')
            if self.current == 'none':
                self.advance()
                j = 0
            else:
                self.take('some')
                j = self.integer()+1
            self.take(')')
            if self.current != ']':
                self.take(',')
            assert (i, j) not in out
            out[i, j] = w*rows[i][0]
        self.take(']')
        return out


table = (folder/'AxialTable.lean').read_text().split('![')[1].split(']')[0]
order = list(map(int, re.findall(r'source(\d+)', table)))
rows = {}
for f in sorted(folder.glob('AxialRows*.lean')):
    for name, block in re.findall(r'def source(\d+) : Source :=\s*(⟨.*?⟩)', f.read_text(), re.S):
        index, data = Reader(block).source()
        assert index == int(name) and index not in rows
        rows[index] = data
assert sorted(rows) == order and len(rows) == 21
archive = json.loads((model/'certificates/pgcert.json').read_text())
original = [{(i, j): unpack(n, d) for i, j, n, d in f['weights']} for f in archive]
original_ids = {i for rec in original for i, j in rec}
assert original_ids - set(rows) == {303} and set(rows) <= original_ids

# Solve the linear correction problem in the seven original rows.
# Read the elementary rational expressions, without executing the source.
import ast


def scalar(expr):
    if isinstance(expr, ast.Constant) and type(expr.value) is int:
        return R(expr.value)
    if isinstance(expr, ast.Name) and expr.id == 'a':
        return a
    if isinstance(expr, ast.UnaryOp) and isinstance(expr.op, ast.USub):
        return -scalar(expr.operand)
    if isinstance(expr, ast.BinOp):
        if isinstance(expr.op, ast.Pow):
            assert isinstance(expr.left, ast.Name) and expr.left.id == 'a'
            assert isinstance(expr.right, ast.Constant) and expr.right.value == 2
            return P(2)
        import operator
        return {ast.Add: operator.add, ast.Sub: operator.sub, ast.Mult: operator.mul,
                ast.Div: operator.truediv}[type(expr.op)](scalar(expr.left), scalar(expr.right))
    raise ValueError(expr)


def corrections():
    pivots = [0, 7, 18, 40, 52, 55, 79]
    source = (folder/'AxialCorrection.lean').read_text()
    expected = {}
    for i, expr in re.findall(r'^  \| (\d+) => (\[.*\])$', source, re.M):
        pairs = ast.parse(expr.replace('^', '**'), mode='eval').body.elts
        expected[int(i)] = {pivots[k.value]: scalar(c) for k, c in (p.elts for p in pairs)}
    raw = pg.equations(order+pivots, 1)
    matrix = basis({k: raw[k][0] for k in pivots})
    assert len(matrix) == 7 and len(expected) == 8
    for i in order:
        actual = solve(matrix, raw[i][0])
        assert not add(actual, scale(expected.get(i, {}), R(-1))), i
    print('Seven independent pivots, eight corrections, and thirteen zero first variations checked.')


corrections()

# Recover the two pure fourth powers by specializing T=1. The fourth
# forward difference is 4! times the x^4 coefficient. Every expression
# here is homogeneous of degree four in the displacements.
samples, linear = pg.progression_rows(sorted(original_ids))
assert set(linear) == {'a', 'a + 1', 'a - 1'}
point = {2: one, 6: zero, 7: one/(2*a), 9: zero, 11: -one/(2*a), 13: zero, 15: one}
cols = {}
nq = nc = nd = 0
for i in order:
    factor, direct, q, c, plane, axes = rows[i]
    assert factor and factor.d.is_one()
    assert {str(f) for f, _ in factor.n.factor()[1]} <= {'a', 'a + 1', 'a - 1'}
    q0, c0, t4 = samples[0][i]
    assert not add(q, scale(q0, -factor)), i
    nq += len(q)
    for degree in range(4):
        cq = evaluate({m: w for m, w in q0.items() if m.count(2) == degree}, point)
        assert not cq
        v = evaluate({m: w for m, w in c0.items() if m.count(2) == degree}, point)
        assert not (factor*v - (2*a*plane if degree == 2 else zero)), i
    x4 = sum((v[i][2]*b for v, b in zip(samples, [1, -4, 6, -4, 1])), zero)/24
    if direct:
        assert not add(c, scale(c0, -factor)), i
        assert not add(axes, scale({0: t4, 4: x4}, -factor)), i
        nc += len(c)
        nd += 1
    else:
        assert not c and not axes
    # Include the two axis readings together with the polynomial coefficients
    # of degrees two and three. Multiplying a cubic restricted to x²T by
    # any linear coordinate makes no contribution to either axis.
    cols[i, 0] = q0 | c0 | {k: v for k, v in [((98,), x4), ((99,), t4)] if v}
    for j, slot in enumerate(free, 1):
        cols[i, j] = {tuple(sorted(m+(slot,))): v for m, v in q0.items()}
assert (nq, nc, nd) == (151, 482, 16)
print(f'Checked {len(rows)} coframe rows, {nq} quadratic and {nc} cubic coefficients.')
print(f'Checked all 21 plane restrictions and {2*nd} fourth-order axis readings.')
for name in ('mixed', 'axes'):
    s = (folder/('Axial'+name.capitalize()+'.lean')).read_text()
    weights = Reader(s.split('Weights : Recipe :=')[1]).weights()
    factor = Reader(s.split('Factor : Form :=')[1]).form()
    assert factor
    if name == 'mixed':
        expected = original[0]
        assert not (factor - 768*P(6)*(P(2)-1))
    else:
        # Recover the weights from scratch on the indicated support.
        # A single right hand side prescribes both pure coefficients.
        assert len(weights) == 43
        mat = basis({key: cols[key] for key in sorted(weights)})
        assert len(mat) == len(weights)
        expected = solve(mat, {(98,): one, (99,): one})
        assert not (factor - 9953280*P(14)*(P(2)-1)*(P(2)-1)*(P(2)-1) *
                    (P(4)-6*P(2)+1)*(5*P(4)-238*P(2)+5) *
                    (P(8)-8*P(6)-2*P(4)-8*P(2)+1))
    assert not add(weights, scale(expected, -factor))
    print(f'{name.capitalize()} combination verified with {len(weights)} multipliers.')
print('Both combinations agree with the E3 coframe data in characteristic zero.')

