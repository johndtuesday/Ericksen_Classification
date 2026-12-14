"""Optional exact check of the scalar test in PolarSystem and PolarReadings.

Use the same archived circuit and arithmetic as check_pivot_rows. Recompute
directional values before forming any combination of the six equations.
No pivot minor used by elimination has to stay nonzero on specialization.
"""
from itertools import combinations_with_replacement
from math import prod

import check_pivot_rows as data
from derive import R, SY, LIN, basis, solve


indices = SY + [192]
one, zero = R(1), R(0)
a = data.a
B, D, k = 2 / data.head, data.tail / data.head, data.k


def value(row, z):
    return sum((c * prod((z.get(i, zero) for i in term), start=one)
                for term, c in row.items()), zero)


def tangent(y):
    return {i: value(g, y) for i, g in data.g.items()}


def correct(i, vals):
    return vals[i] - sum((c * vals[j] for j, c in data.wt[i].items()), zero)


def squares(y):
    z = tangent(y)
    q = {i: value(data.raw[i][1], z) for i in LIN + indices}
    return {i: correct(i, q) for i in indices}


def cubes(x, t):
    # Reconstruct the second graph coefficient from the seven pivot
    # equations in this direction. Neither off nor cub is used here.
    y = {2: x, 7: t/(2*a), 11: -t/(2*a), 15: t}
    z = tangent(y)
    q = {i: value(data.raw[i][1], z) for i in LIN + indices}
    v = {j: -sum((c*q[i] for i, c in solve(data.matrix, data.axis(j)).items()), zero)
         for j in data.solved}
    assert all(not (value(data.raw[i][0], v) + q[i]) for i in LIN)
    zv = {j: z.get(j, zero) + v.get(j, zero) for j in set(z) | set(v)}
    cubic = {}
    for i in LIN + indices:
        _, Q, C = data.raw[i]
        cubic[i] = value(C, z) + value(Q, zv) - q[i] - value(Q, v)
    return {i: correct(i, cubic) for i in indices}


rows = [squares({i: one, j: one}) for i, j in combinations_with_replacement(data.free, 2)]
assert len(rows) == 28
X, T, plus, minus = (cubes(x, t) for x, t in [(one, zero), (zero, one), (one, one), (one, -one)])
signal, error = {}, {}
for i in indices:
    second = (plus[i] - minus[i])/2 - T[i] - B*X[i]
    signal[i] = (plus[i] + minus[i])/2 - X[i] - D*X[i] - B*second
    error[i] = T[i] - D*second - k*signal[i]

# Solve using the readings alone, with the target signal normalized to 1.
# Check the equalities after cancellation of all intermediate denominators.
columns = {i: {j: row[i] for j, row in enumerate(rows + [error, signal]) if row[i]}
           for i in indices}
b = solve(basis(columns), {29: one})


def dot(row):
    return sum((c*row[i] for i, c in b.items()), zero)


assert all(not dot(row) for row in rows + [error])
assert not (dot(signal) - one)
assert all(not (b.get(i, zero) - data.syzygy.get(i, zero)/data.norm) for i in indices)
print("28 quadratic readings and four plane readings per equation verified.")
print("The resulting six coefficients annihilate all 29 constraints and give signal 1.")

# This checks specialization of the finished witness, not constant rank of
# the constraint matrix. The input factors were checked in check_pivot_rows.
entries = [c for row in rows + [X, T, plus, minus, error, signal, b] for c in row.values()]
used = set()
for den in {str(c.d): c.d for c in entries}.values():
    for f, _ in den.factor()[1]:
        used.add(str(f/f.leading_coefficient()))
assert used <= data.permitted, sorted(used - data.permitted)
print("All readings and normalized coefficients use only the previously checked factors.")

# Evaluate the six literal polynomial expressions in PolarVector over
# the same rational function field. Accept only integer polynomial syntax.
import ast
from pathlib import Path


def evaluate(node):
    if isinstance(node, ast.Name):
        return {"s": data.s, "u": data.u, "a": a}[node.id]
    if isinstance(node, ast.Constant) and type(node.value) is int:
        return R(node.value)
    if isinstance(node, ast.UnaryOp) and isinstance(node.op, ast.USub):
        return -evaluate(node.operand)
    if isinstance(node, ast.BinOp):
        left = evaluate(node.left)
        if isinstance(node.op, ast.Pow):
            assert isinstance(node.right, ast.Constant) and type(node.right.value) is int
            assert 0 <= node.right.value <= 16
            return prod((left for _ in range(node.right.value)), start=one)
        right = evaluate(node.right)
        if isinstance(node.op, ast.Add):
            return left + right
        if isinstance(node.op, ast.Sub):
            return left - right
        if isinstance(node.op, ast.Mult):
            return left * right
    raise ValueError(ast.dump(node))


source = (Path(__file__).resolve().parents[1] / "AppendixJ/PolarVector.lean").read_text()
terms = source.split("def proposed ", 1)[1].split("![", 1)[1].split("]", 1)[0]
assert [t.strip() for t in terms.split(",")] == [f"candidate{i} s u a" for i in indices]
literals = ",".join(source.split(f"def candidate{i} ", 1)[1].split(":=", 1)[1].split("\n\n", 1)[0]
                    for i in indices)
expr = ast.parse("[" + literals.replace("^", "**") + "]", mode="eval").body
candidate = dict(zip(indices, map(evaluate, expr.elts), strict=True))
s, u = data.s, data.u
x = a*a
H = (s-u)*(u-1)
J = s*H*x*x - (s*s*u + 3*s*s + 3*s*u*u - 14*s*u + 3*s + 3*u*u + u)*x/3 + H
alt = s*(s-u)*x*x + (s*s + 3*s*u - 3*s - u)*x - 3*(s-u)
L = (s*s*H*x*x*x*x - s*(s-1)*(2*s*u + 9*s - 9*u*u - 2*u)*x*x*x/9
     - 2*(s*s*s + s*s*u*u + 9*s*s*u - 11*s*s - 11*s*u*u + 9*s*u + s + u*u)*x*x/9
     - (s-1)*(2*s*u - 9*s + 9*u*u - 2*u)*x/9 + H)
E3 = s*s*(u-1)*x*x*x - s*(s*u + 4*s - 4*u - 1)*x*x/3 - (s*s + 4*s*u - 4*s - u)*x/3 + s-u
N = data.gm*(L - ((s-u)*x + u-1)*E3/3)
gain = -144*(u-1)*(u-1)*(s-u)*data.gp*alt*J
divisor = x*data.D*data.D
slope_den = u*(s-1)*x*L
assert not k*slope_den - N
factor = 18*a*(u-1)*(s-u)*data.gm*alt*J
assert all(not (candidate[i] - factor*data.syzygy[i]) for i in indices)


def apply_candidate(row):
    return sum((candidate[i]*row[i] for i in indices), zero)


last = {i: error[i] + k*signal[i] for i in indices}
assert all(not apply_candidate(row) for row in rows)
assert not (divisor*apply_candidate(signal) - gain*slope_den)
assert not (divisor*apply_candidate(last) - gain*N)
print("Six literal Lean polynomials agree with the cleared coefficient vector.")
print("All 30 scalar equalities in Polar.Pairings verified outside Lean.")
