"""External arithmetic check for JetDeterminants.lean.

Run with the repository's Python requirements. Rebuild the two right-hand
sides from the sparse first derivative, reconstruct the archived blocks,
and retain every scalar in the determinant. The parser reads the displayed
coefficient lists only. It does not interpret Lean proofs or replace the
kernel, and no arithmetic result is imported into Lean.
"""
import re
import sys
from functools import lru_cache
from pathlib import Path

import flint
import sympy as sp
from sympy.polys.rings import ring

if not __debug__:
    raise SystemExit("Run this check without Python optimization.")
base = Path(__file__).resolve().parents[1]
src = base / "AppendixJ"
archive = base.parent / "verification/checks/symmetry-boundary"
sys.path.insert(0, str(archive))
import tangent as replay

F, h, u = replay.F, replay.h, replay.u
s = 1 + h*(u-1)
P, *X = ring("x0:17", F)
pairs = ((0, 1), (0, 2), (1, 2))


def cases(file, name):
    body = (src / (file + ".lean")).read_text().split("def " + name + " ", 1)[1].split("\n\n")[0]
    return [(tuple(map(int, i.split(","))), line)
            for i, line in re.findall(r"^  \| ([0-9,]+) => (.*)$", body, re.M)]


@lru_cache(None)
def scalar(text):
    text = text.replace("⁻¹", "**(-1)").replace("^", "**")
    for i, value in enumerate(("(1+h*(u-1))", "1", "u")):
        text = text.replace("d " + str(i), value)
    return F.from_expr(sp.sympify(text, locals={"r": -replay.H}))


def weighted(line, pattern):
    """Read sums of scalar multiples. Parentheses may contain sums."""
    while line:
        m = re.match(pattern, line)
        c = F.one
        if not m:
            pre, line = line.split(" : ℂ) • ", 1)
            assert pre.startswith("(")
            c = scalar(pre[1:])
            m = re.match(pattern, line)
        assert m, line
        yield c, m.groups()
        line = line[m.end():]
        if line:
            assert line.startswith(" + ")
            line = line[3:]


def compare(name, observed):
    block = {}
    for i, j, terms in replay.RAW[name][2]:
        assert (i, j) not in block
        block[i, j] = sum((sp.prod(X[k] for k in mon)*replay.coeff(c)
                           for mon, c in terms), P.zero)
    expected = {k: v for k, v in block.items() if v}
    observed = {k: v for k, v in observed.items() if v}
    for k in sorted(set(expected) | set(observed)):
        assert observed.get(k, P.zero) == expected.get(k, P.zero), (name, k)
    print(name, len(expected), "nonzero entries agree", flush=True)


def reconstruct():
    y = [P.zero for _ in range(27)]
    for (i,), expr in cases("LabelJet", "labelPart"):
        for c, (j, k) in weighted(expr, r"\(x (\d+) \* x (\d+)\)"):
            y[i] += X[int(j)]*X[int(k)]*c
    for (i,), expr in cases("LabelJet", "labelSymbol"):
        for c, (j,) in weighted(expr, r"q (\d+)"):
            y[i] += X[9+int(j)]*c
    compare("Y", {(i, 0): p for i, p in enumerate(y)})
    rhs = []
    for p, (i, j) in enumerate(pairs):
        for k in range(9):
            rhs.append(sum(y[9*j+k].diff(X[n])*y[9*i+n] -
                           y[9*i+k].diff(X[n])*y[9*j+n] for n in range(9))
                       - sum(X[3*p+m]*y[9*m+k] for m in range(3)))
    compare("J", {(i, j): p.diff(X[j]) for i, p in enumerate(rhs) for j in range(9)})
    compare("N", {(i, j): p.diff(X[9+j]) for i, p in enumerate(rhs) for j in range(6)})
    e = {}
    for (i, j), expr in cases("JetRestore", "restore"):
        e[6*i+j] = sum((rhs[int(k)] if var == "R" else X[15+int(k)])*c
                       for c, (var, k) in weighted(expr, r"([Rt]) (\d+)"))
    assert len(e) == 18
    compare("E", {(i, 0): p for i, p in e.items()})
    indices = re.search(r"def lowerIndex .*?!\[([0-9,]+)\]",
                        (src / "JetRestore.lean").read_text())[1]
    low = {}
    for n, a in enumerate(map(int, indices.split(","))):
        p, k = divmod(a, 9)
        i, j = pairs[p]
        low[n, 0] = rhs[a] - sum(y[9*i+k].diff(X[9+m])*e[6*j+m] -
                                  y[9*j+k].diff(X[9+m])*e[6*i+m] for m in range(6))
    assert len(low) == 11
    compare("low", low)
    compare("C", {(6*i+j, 6*k+j): X[3*i+k]
                  for i in range(3) for j in range(6) for k in range(3)})
    linear = {}
    for (i,), expr in cases("JetResidual", "residual"):
        for c, (var, j, k) in weighted(expr, r"([BC]) (\d+) (\d+)"):
            col = (27*int(j) if var == "B" else 81+6*int(j)) + int(k)
            assert (i, col) not in linear
            linear[i, col] = P.one*c
    compare("L", linear)


    terminal = {}
    for (i, j), expr in cases("JetTerminal", "terminal"):
        for c, (var, p, k) in weighted(expr, r"([BC]) (\d+) (\d+)"):
            col = (27*int(p) if var == "B" else 81+6*int(p)) + int(k)
            assert (2*i+j, col) not in terminal
            terminal[2*i+j, col] = P.one*c
    compare("T", terminal)
    orders = list(dict.fromkeys(i for i, _, _ in replay.RAW["L"][2]))
    assert orders == list(range(45))
    kept = [i for i, _, row in replay.RAW["low"][2] if row]
    selected = re.search(r"def seedIndex .*?!\[([0-9,]+)\]",
                         (src / "JetCylinder.lean").read_text(), re.S)[1]
    assert kept == list(map(int, selected.split(","))) == [0, 3, 4, 6, 7, 8, 10]
    for case in ("cylinder-angle-relative", "cylinder-normal-sections",
                 "cylinder-collision-E3", "cylinder-endpoints-E4"):
        assert (archive.parent / case / "circuit.json").read_bytes() == (archive / "circuit.json").read_bytes()
    print("Seven lower rows and 45 residuals agree in order across the four cylinder checks.")
    return y, [e[i] for i in range(18)], [low[i, 0] for i in range(11)], rhs, linear


# Reduce the derivative at [w b, -v b, b, 0, 0], with b = (1,v,w),
# in the basis 1,v,w,vw over Q(h,u). A missing term denotes zero.
@lru_cache(None)
def power(m):
    if any(m[9:]):
        return None
    a = m[1]+m[3]+2*m[4]+m[5]+m[7]
    b = m[0]+m[1]+2*m[2]+m[5]+m[8]
    coeff = (-1)**sum(m[3:6])*(h-1)**(a//2)*(-h)**(b//2)
    return a % 2 + 2*(b % 2), coeff


def at_center(poly):
    parts = [F.zero]*4
    for m, c in poly.items():
        term = power(m)
        if term:
            i, t = term
            parts[i] += c*t
    values = [(i, t) for i, t in enumerate(parts) if t]
    assert len(values) <= 1
    return values[0] if values else None


def jacobian(y, e, low, rhs, linear):
    # The velocities vanish. Thus the derivative of R' times the
    # velocity drops out, as does the derivative of the bracket times E.
    assert not any(at_center(p) for p in y + e + low)
    J = [[at_center(p.diff(x)) for x in X[:15]] for p in rhs]
    head = [at_center(x) for x in X[:9]]
    values, parity = {}, {}
    for k, x in enumerate(X):
        def delta(poly):
            return replay.prod(at_center(poly.diff(x)), (replay.sc[k], F.one))
        dy, de = list(map(delta, y)), list(map(delta, e))
        def dot(a, b):
            total = None
            for i, j in zip(a, b, strict=True):
                total = replay.add(total, replay.prod(i, j))
            return total
        blocks = [dot(row, dy[i*9:i*9+9] + de[i*6:i*6+6])
                  for i in range(3) for row in J]
        blocks += [dot(head[i*3:i*3+3], de[j::6]) for i in range(3) for j in range(6)]
        col = list(map(delta, low)) + [None]*45
        for (i, j), weight in linear.items():
            col[11+i] = replay.add(col[11+i], replay.prod(at_center(weight), blocks[j]))
        for i, z in enumerate(col):
            if z:
                assert parity.setdefault(i, z[0]) == z[0]
                values[i, k] = z[1]
    expected = {key: F.from_expr(z) for key, z in replay.build().items()}
    assert values == expected
    print("All 56 by 17 Jacobian entries agree after the column character change.")
    return values, parity


def minor(values, parity, selection):
    # Clear each row separately, tracking the complete multiplier.
    rows, cols = selection
    ctx = flint.fmpz_mpoly_ctx.get(["h", "u"])
    matrix, multiplier = [], F.one
    for i in rows:
        row = [values.get((i, k), F.zero) for k in cols]
        den = F.one.denom
        for t in row:
            den = den.lcm(t.denom)
        ps = [t.numer*(den//t.denom) for t in row]
        integer = int(sp.ilcm(1, 1, *(int(c.denominator) for p in ps for c in p.values())))
        multiplier *= F.from_expr(den.as_expr())*integer
        matrix.append([ctx.from_dict({m: int(c) for m, c in (p*integer).items()}) for p in ps])
    # Fraction-free condensation. Check every polynomial division exactly.
    sign, last = 1, ctx.constant(1)
    for k in range(13):
        pivot = next(i for i in range(k, 14) if matrix[i][k])
        if pivot != k:
            matrix[k], matrix[pivot] = matrix[pivot], matrix[k]
            sign *= -1
        a = matrix[k][k]
        for i in range(k+1, 14):
            for j in range(k+1, 14):
                n = matrix[i][j]*a - matrix[i][k]*matrix[k][j]
                assert not n % last
                matrix[i][j] = n//last
        last = a
    value = sum(int(c)*h**int(i)*u**int(j) for (i, j), c in matrix[-1][-1].to_dict().items())
    result = sign*value/multiplier
    char = 0
    for bit, square in ((1, h-1), (2, -h)):
        power_sum = (sum(bool(parity[i] & bit) for i in rows)
                     - sum(bool(replay.sc[k] & bit) for k in cols))
        degree, odd = divmod(power_sum, 2)
        result *= square**degree
        char += bit*odd
    return char, result


def identities(values, parity):
    text = (src / "JetTables.lean").read_text()
    table = [tuple(map(int, t)) for t in re.findall(r"\((\d+),(\d+),(\d+)\)", text)]
    q = list(map(int, re.search(r"def progressionCoeff .*?!\[([^\]]+)\]", text, re.S)[1].split(",")))
    assert len(table) == len({(i, j) for i, j, c in table}) == 132 and len(q) == 15
    # Check the identities as rational functions before any specialization.
    char, first = minor(values, parity, replay.ORDINARY)
    x, y = 1/s-1, u-1
    positive = sum(c*x**i*y**j for i, j, c in table)
    assert char == 1  # a single v
    assert first*u**5*s**3*(y/s)**12 == 8053063680*h**5*(h-1)**6*(h*u+1)*positive
    print("Ordinary identity holds over Q(h,u) with character v and all 132 terms.", flush=True)
    char, second = minor(values, parity, replay.PROGRESSION)
    assert char == 0
    # h = -1/u. Verify the denominator survives restriction.
    def restrict(p):
        return sum(F.from_expr(sp.Rational(c))*(-1/u)**i*u**j for (i, j), c in p.items())
    den = restrict(second.denom)
    assert den
    assert (restrict(second.numer)*u**24 ==
            -103079215104*(u+1)**2*sum(c*y**i for i, c in enumerate(q))*den)
    print("Progression identity holds over Q(u) with trivial character and all 15 terms.")


if __name__ == "__main__":
    identities(*jacobian(*reconstruct()))
