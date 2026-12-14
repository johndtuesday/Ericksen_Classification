"""Cross-check the Lean endpoint data against the registered E4 calculation.

Run with the verification environment, from anywhere in a complete checkout.
This transcription test is independent of the kernel proof of membership.
"""
import ast
import os
from pathlib import Path
import re
import sys

if not __debug__:
    raise RuntimeError("Run with assertions enabled")
sys.dont_write_bytecode = True
root = Path(__file__).resolve().parents[1]
source = root / "AppendixJ"
model = root.parent / "verification/checks/cylinder-endpoints-E4"
sys.path.insert(0, str(model))
os.chdir(model)
import replay as e4
from end import end

K = e4.K
h, u, angle = K.gens()
s = 1 + h*(u - 1)
two = K.constant(2)


def expr(text):
    """Increasing powers of u outside and of h inside."""
    return K.from_dict({(i, j, 0): x for j, row in enumerate(ast.literal_eval(text))
                        for i, x in enumerate(row) if x})


def source_text(name):
    return (source / ("Endpt" + name + ".lean")).read_text(encoding="utf-8")


def pull(p, gap=False):
    return p.compose(2*u-1 if gap else s, u, angle, ctx=K)


cases = [("First", "endC3"), ("Second", "endC5"), ("Third", "endC4"), ("Gap", "h2cert15")]
records = [e4.load(name) for _, name in cases]
ids = sorted(set().union(*(e4.ids3(cert) for cert in records)))
table = source_text("Table")
assert ids == ast.literal_eval(table.split("def index")[1].split("!")[1].splitlines()[0])
assert ids == list(map(int, re.findall(r"=> q(\d+)", table)))
q = end(set(ids))
den = [expr(x) for x in re.findall(r"=> Gap.polynomial (.*)", table)]
assert len(ids) == len(den) == 40
count = 0
for j, i in enumerate(ids):
    block = table.split(f"def q{i} :")[1].split("\n\n")[0]
    terms = re.findall(r"⟨(\d+),(\d+),Gap.polynomial (.*?)⟩", block)
    coefficients = {(int(b), int(c)): expr(pol) for b, c, pol in terms}
    assert len(terms) == len(coefficients) and coefficients.keys() == q[i].keys()
    assert den[j]
    for key, t in q[i].items():
        assert pull(t.d) and coefficients[key]*pull(t.d) == den[j]*pull(t.n), (i, key)
    count += len(terms)

powers = factors = 0
for (cut, name), cert in zip(cases, records, strict=True):
    gap = cut == "Gap"
    order = [i for i, _, _ in cert["powers"]]
    assert len(set(order)) == len(order) == 8
    for k, (_, degree, terms) in enumerate(cert["powers"]):
        code = source_text(cut + str(k))
        assert f"checkPower .{cut.lower()} {k} {degree} " in code
        d = expr(re.search(r"Den : Form := Gap.polynomial (.*)", code)[1])
        items = re.findall(r"⟨(\d+),(\d+),Gap.polynomial (.*?)⟩", code)
        assert d
        for (j, key, p), (i, m, n, b) in zip(items, terms, strict=True):
            assert ids[int(j)] == i
            assert int(key) == sum(64**(7-order.index(x)) for x in m)
            scale = den[int(j)]
            if gap:
                scale = scale.compose(two, u, angle, ctx=K)
            assert scale and pull(e4.poly(b), gap)
            assert expr(p)*scale*pull(e4.poly(b), gap) == d*pull(e4.poly(n), gap), (cut, k, i)
            factors += 1
        powers += 1
print(f"Endpoint transcription passed for {len(ids)} rows, {count} coefficients, "
      f"{powers} powers and {factors} multipliers.")


# Read the nine combinations as arithmetic, without executing source text.
# The input polynomials here are the original jets, before elimination.
from end import ev, PIV, DORM
from symbolic import R, A, S, U


def scalar(text):
    def read(node):
        if isinstance(node, ast.Constant) and isinstance(node.value, int):
            return R(node.value)
        if isinstance(node, ast.Name):
            return env[node.id]
        if isinstance(node, ast.UnaryOp) and isinstance(node.op, ast.USub):
            return -read(node.operand)
        if isinstance(node, ast.BinOp):
            x = read(node.left)
            if isinstance(node.op, ast.Pow):
                assert isinstance(node.right, ast.Constant) and 0 <= node.right.value <= 5
                return R(x.n**node.right.value, x.d**node.right.value)
            y = read(node.right)
            if isinstance(node.op, ast.Add):
                return x + y
            if isinstance(node.op, ast.Sub):
                return x - y
            if isinstance(node.op, ast.Mult):
                return x*y
        raise ValueError(text)
    return read(ast.parse(text.replace("^", "**"), mode="eval").body)


m = R(U-1, S-U)
env = {"a": R(A), "m": m, "p": R(S)*m}
adjust = source_text("Adjust")
for name, exp in re.findall(r"let (w|D) := (.*)", adjust):
    env[name] = scalar(exp)
combinations = {}
for i, rhs in re.findall(r"\| (\d+) => ([^|]+)", adjust.split("theorem adjust_map")[0]):
    rhs = " ".join(rhs.split()).replace("f i", "f "+i)
    if rhs.startswith("f "):
        rhs = "(1) • " + rhs
    weights = {}
    while rhs:
        hit = re.fullmatch(r"([+-]?) ?\((.*?)\) • f (\d+)(.*)", rhs)
        sign, expr_text, n, rhs = hit.groups()
        assert int(n) not in weights
        weights[int(n)] = (-1 if sign == "-" else 1)*scalar(expr_text)
        rhs = rhs.strip()
    combinations[int(i)] = weights
assert len(combinations) == 9
assert set(combinations) <= set(ids)
raw = {i: e4.jets(f, None)[:2] for i, f in e4.necessary(sorted(set(ids + PIV + DORM))).items()}
z = {j: {(j,): R(1)} for j in range(2, 17)}
z.update({5: {}, 7: {(11,): R(-1)}, 8: {(13,): R(S-1, 2*(U-1))},
          10: {(14,): R(1), (15,): R(1)}, 12: {}})
project = e4.substitution(z)
for i in ids:
    first, second = {}, {}
    comb = combinations.get(i, {i: R(1)})
    for j, c in comb.items():
        first = e4.add(first, e4.scale(raw[j][0], c))
        second = e4.add(second, e4.scale(raw[j][1], c))
    assert not first, ("linear variation", i)
    lead = ev(comb[i])
    assert lead
    on_plane = project({k: ev(c) for k, c in second.items() if ev(c)})
    assert not e4.sub(on_plane, q[i], lead), ("restricted quadratic", i)
print("All 40 corrected rows agree before the cuts, including nine moving corrections.")
