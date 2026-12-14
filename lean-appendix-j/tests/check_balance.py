"""Compare the explicit tables of J.5.2 with the archived coframe over Q(s,u,a).

Run with the repository's Python requirements. Importing check_polar also
recomputes all 30 equalities from the equations. Here we compare each row
before taking any linear combination. Only arithmetic literals are read
from the Lean sources. No result of this program is used by Lean.
"""
import ast
from itertools import combinations_with_replacement
from math import prod
from pathlib import Path

if not __debug__:
    raise SystemExit("Run with assertions enabled.")
from check_polar import R, X, T, plus, minus, indices, one, zero, a, data

src = Path(__file__).resolve().parents[1] / "AppendixJ"
table = (src / "BalanceTable.lean").read_text()
binary = (src / "BalanceBinary.lean").read_text()
m, p = data.m, data.p
env = dict(m=m, p=p, a=a)


def arithmetic(node):
    if isinstance(node, ast.Name):
        return env[node.id]
    if isinstance(node, ast.Constant) and type(node.value) is int:
        return R(node.value)
    if isinstance(node, ast.List):
        return [arithmetic(t) for t in node.elts]
    if isinstance(node, ast.UnaryOp) and isinstance(node.op, ast.USub):
        return -arithmetic(node.operand)
    if isinstance(node, ast.BinOp):
        x = arithmetic(node.left)
        if isinstance(node.op, ast.Pow):
            assert isinstance(node.right, ast.Constant) and type(node.right.value) is int
            assert 0 <= node.right.value <= 16
            return prod([x] * node.right.value, start=one)
        y = arithmetic(node.right)
        if isinstance(node.op, ast.Add):
            return x + y
        if isinstance(node.op, ast.Sub):
            return x - y
        if isinstance(node.op, ast.Mult):
            return x * y
        if isinstance(node.op, ast.Div):
            assert y
            return x / y
    raise ValueError(ast.dump(node))


def literal(source, name):
    body = source.split("def " + name + " ", 1)[1].split(":=", 1)[1].split("\n\n", 1)[0]
    expr = body.replace("![", "[").replace("mixed m p a", "mixed").replace("^", "**")
    return arithmetic(ast.parse("(" + expr + ")", mode="eval").body)


env["mixed"] = literal(table, "mixed")
cols = [literal(table, f"column{j}") for j in range(5)]
assert indices == [32, 35, 53, 80, 113, 192] and all(len(c) == 6 for c in cols)
assert data.free == [2, 6, 7, 9, 11, 13, 15]
pairs = set(combinations_with_replacement(data.free, 2))
for r, i in enumerate(indices):
    b, c, d, e, f = (col[r] for col in cols)
    coeff = {(6, 9): a*b, (7, 9): -3*m*b, (9, 11): -3*m*b + 2*a*c, (9, 15): c,
             (6, 13): d, (7, 13): e, (11, 13): e + 2*a*f, (13, 15): f}
    assert set(data.q[i]) <= pairs
    for key in pairs:
        assert not (data.q[i].get(key, zero) - coeff.get(key, zero)), (i, key)
print("All 168 quadratic coefficients match the five products in BalanceTable.")

head = literal(binary, "head")
v = literal(binary, "multipliers")
assert len(v) == 6
for r, i in enumerate(indices):
    actual = (X[i], (plus[i]-minus[i])/2 - T[i], (plus[i]+minus[i])/2 - X[i], T[i])
    if i == 192:
        expected = [literal(binary, key) for key in ("xxx", "xxt", "xtt")] + [zero]
    else:
        expected = [head*v[r]/((m+1)*(a*a*p+1)), 2*v[r]+2*m/(m+1)*cols[0][r],
                    (a*a*p-1)*v[r]/((p+1)*a*a), zero]
    for k, (x, y) in enumerate(zip(actual, expected, strict=True)):
        assert not (x - y), (i, k)
print("All 24 binary cubic coefficients match BalanceBinary, including the graph correction.")
