"""External, exact comparison of both cleared matrices with J.1.9.

The independent Jacobian comes from check_jet_replay. The polynomials
whose determinants are taken here are read from the Lean sources. No
polynomial division performed on a generic matrix is specialized at a
possibly singular pivot. The progression is formed before elimination.
"""
import ast
import re
from math import prod

if not __debug__:
    raise SystemExit("Run with assertions enabled.")
from check_jet_replay import src, jacobian, reconstruct, replay, F, flint, sp, h, u, s

values, parity = jacobian(*reconstruct())
ctx = flint.fmpz_mpoly_ctx.get(["h", "u"])
H, U = ctx.gens()
S = 1 + H*(U-1)


def polynomial(t):
    if isinstance(t, ast.Constant) and type(t.value) is int:
        return ctx.constant(t.value)
    if isinstance(t, ast.Name):
        return dict(s=S, u=U, h=H)[t.id]
    if isinstance(t, ast.UnaryOp) and isinstance(t.op, ast.USub):
        return -polynomial(t.operand)
    if isinstance(t, ast.BinOp):
        x = polynomial(t.left)
        if isinstance(t.op, ast.Pow):
            assert isinstance(t.right, ast.Constant) and type(t.right.value) is int
            assert 0 <= t.right.value <= 16
            return x**t.right.value
        y = polynomial(t.right)
        if isinstance(t.op, ast.Add):
            return x+y
        if isinstance(t.op, ast.Sub):
            return x-y
        if isinstance(t.op, ast.Mult):
            return x*y
    raise ValueError(ast.dump(t))


def terms(text, key):
    return [z.strip() for z in text.split("def " + key + " ", 1)[1].split("![", 1)[1]
            .split("]", 1)[0].split(",")]


def row(text, name):
    result = [polynomial(ast.parse("(" + t.replace("^", "**") + ")", mode="eval").body)
              for t in terms(text, name)]
    assert len(result) == 14
    return result


def restrict(q):
    return sum(F.from_expr(sp.Rational(c))*(-1/u)**i*u**j for (i, j), c in q.items())


def embed(q):
    return sum((int(c)*h**int(i)*u**int(j) for (i, j), c in q.to_dict().items()), F.zero)


def det(A):
    A = [line[:] for line in A]
    sign, last = 1, ctx.constant(1)
    for k in range(13):
        r = next(i for i in range(k, 14) if A[i][k])
        if r != k:
            A[r], A[k] = A[k], A[r]
            sign *= -1
        for i in range(k+1, 14):
            for j in range(k+1, 14):
                x = A[k][k]*A[i][j] - A[i][k]*A[k][j]
                assert not x % last
                A[i][j] = x//last
        last = A[k][k]
    return sign*A[-1][-1]


chars = (src / "BalanceCharacters.lean").read_text()
signs = ["1", "v", "w", "v*w"]
selection = (src / "HeisenbergMinors.lean").read_text()
data = (src / "JetTables.lean").read_text()
co = [tuple(map(int, t)) for t in re.findall(r"\((\d+),(\d+),(\d+)\)", data)]
cp = list(map(int, terms(data, "progressionCoeff")))
assert len(co) == 132 and len(cp) == 15
seen = set()
for name, title, (rows, cols) in [("Off", "Ordinary", replay.ORDINARY),
                                  ("On", "Progression", replay.PROGRESSION)]:
    assert terms(chars, "col" + name + "Sign") == [signs[replay.sc[k]] for k in cols]
    assert terms(chars, "row" + name + "Sign") == [signs[parity.get(i, 0)] for i in rows]
    assert list(map(int, terms(selection, "heisenberg" + title + "Rows"))) == rows
    assert list(map(int, terms(selection, "heisenberg" + title + "Columns"))) == cols
    mat = (src / ("BalanceMatrix" + name + ".lean")).read_text()
    suffix = " h u" if name == "Off" else " u"
    assert terms(mat, "matrix" + name) == [f"row{name}{i}" + suffix for i in range(14)]
    A = [row(mat, f"row{name}{i}") for i in range(14)]
    D = row(chars, name.lower() + "Scale")
    count = 0
    for i, r in enumerate(rows):
        for j, c in enumerate(cols):
            x = values.get((r, c), F.zero)
            if x:
                seen.add((r, c))
                count += 1
            if name == "On":
                den = restrict(x.denom)
                assert den
                x = restrict(x.numer)/den
            assert embed(A[i][j]) == embed(D[i])*x, (r, c)
    if name == "Off":
        assert prod(D) == H**6*U**11*(H-1)**11*S**9
        P = sum(c*(1-S)**i*(U-1)**j*S**(12-i) for i, j, c in co)
        assert det(A)*(U-1)**12 == -8053063680*H**12*U**6*(H-1)**17*S**6*(H*U+1)*P
    else:
        assert prod(D) == U**36*(U+1)**14
        Q = sum(c*(U-1)**i for i, c in enumerate(cp))
        assert det(A) == -103079215104*U**12*(U+1)**16*Q
    print(title, "196 entries and cleared polynomial identity verified,", count,
          "nonzero entries before specialization.")
print(len(seen), "distinct nonzero entries across both selections.")
