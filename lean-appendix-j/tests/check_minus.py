"""Compare the negative-divisor Lean numerators and all their multipliers
with the exact coframe calculation in J.7.3, before identifying free variables.

The two certificates prescribe the row choices, multipliers and cuts.
This script checks their transcription. Lean proves the polynomial identities,
the sequential ideal memberships, and the effect of the cuts independently.
"""
import ast
import json
import re
import sys
from pathlib import Path

import sympy as sp

if not __debug__:
    raise SystemExit("Run with assertions enabled.")
root = Path(__file__).resolve().parents[1]
src = root / "AppendixJ"
check = root.parent / "verification/checks/cylinder-endpoints-E4"
sys.path.insert(0, str(check))
from confluent import cof

s, a, r = sp.symbols("s a r")


def rational(n, d):
    return sp.cancel((sp.sympify(n) / sp.sympify(d)).subs(s, r / a**4))


def coefficients(f):
    return [((j + 64*k), int(c)) for (j, k), c in
            sp.Poly(sp.cancel(f), a, r, domain=sp.ZZ).terms() if c]


def body(text, name):
    return text.split("def " + name + " :", 1)[1].split(":=", 1)[1].split("\n\n", 1)[0].strip()


def read(name):
    return (src / ("Minus" + name + ".lean")).read_text(encoding="utf-8")


cases = [json.loads((check / "certificates" / (n + ".json")).read_text())
         for n in ["genminus", "progminuscert"]]
keys = sorted({i for case in cases for _, _, terms in case["powers"] for i, *_ in terms})
entries, table = read("Entries"), read("Table")
assert ast.literal_eval(body(entries, "index")[1:]) == keys
for ordered in [body(entries, "numerator")[1:], body(table, "table")]:
    assert ast.literal_eval(ordered.replace("q", "")) == keys
dens = entries.split("def denominator ", 1)[1].split("![", 1)[1].split("]", 1)[0]
den = dict(zip(keys, map(sp.sympify, dens.split(",")), strict=True))
rows, graph, pivots = cof(keys)
assert sorted(pivots) == [3, 5, 10, 12, 13, 16]
expected = {3: {6: -1/a, 7: -1/r, 11: -3-1/r, 4: -a/r, 14: -1/a, 15: -1/a},
            5: {8: 1/a}, 10: {11: 3*a, 14: 1, 15: 1}, 12: {14: 1/a}, 13: {}, 16: {}}
for i, v in graph.items():
    actual = {k: rational(str(c.n), str(c.d)) for (k,), c in v.items() if c.n}
    assert actual == {k: sp.cancel(c) for k, c in expected.get(i, {i: 1}).items()}
count = 0
sizes = {}
for i in keys:
    raw = body(table, "q" + str(i))
    tuples = ast.literal_eval(raw.replace("⟨", "(").replace("⟩", ")"))
    coeff = {}
    for j, k, b, t, n in tuples:
        assert j <= k and b >= 0 and t >= 0 and n
        coeff[j, k] = coeff.get((j, k), 0) + a**b*r**t*n
    assert set(coeff) == set(rows[i])
    for jk, c in rows[i].items():
        assert sp.cancel(coeff[jk] - den[i]*rational(str(c.n), str(c.d))) == 0, (i, jk)
    count += len(tuples)
    sizes[i] = len(tuples)
assert (len(keys), count) == (22, 818)
print("22 numerator rows, 818 terms, and six solved variables agree before both cuts")
second_group = ast.literal_eval(body(read("Requirements"), "remaining"))
assert second_group == [43, 47, 49, 56, 79, 178, 179, 187, 188, 198, 213]
assert sum(sizes[i] for i in second_group) == 685
assert [sizes[i] for i in (56, 178, 179)] == [134, 135, 157]
assert sorted(int(p.stem.removeprefix("MinusMatch")) for p in src.glob("MinusMatch*.lean")) == [
    i for i in keys if i not in second_group]
final = (src / "ExactComparison.lean").read_text(encoding="utf-8")
assert sorted(int(p.stem.removeprefix("ExactMatch")) for p in src.glob("ExactMatch*.lean")) == second_group
for row in second_group:
    name = f"comparison{row}"
    proof = (src / f"ExactMatch{row}.lean").read_text(encoding="utf-8")
    assert f"theorem {name} : Entry s u a {keys.index(row)}" in proof
    assert f"exact {name} c" in final
print("All 22 coframe comparison indices accounted for")
dependencies = []
for on, case in enumerate(cases):
    used = {i for _, _, terms in case["powers"] for i, *_ in terms}
    dependencies.append(used.intersection(second_group))
    order = [i for i, _, _ in case["powers"]]
    assert order == ([9, 4, 8, 7, 11, 14, 15] if on else [9, 4, 6, 7, 2, 14, 15])
    assert case["cuts"] == ({"6": [8, 1], "2": [15, -1]} if on
                            else {"8": [6, 1], "11": [4, 1]})
    for j, e, terms in case["powers"]:
        name = ("progression" if on else "open") + str(j)
        text = read(("On" if on else "Off") + str(j))
        got = ast.literal_eval(body(text, name + "Factors").replace("q", ""))
        scalar = ast.literal_eval(body(text, name + "Scalar"))
        D = -sum(n*a**(b % 64)*r**(b // 64) for b, n in scalar)
        assert D != 0 and coefficients(-D) == scalar
        assert f"verify {str(bool(on)).lower()} {order.index(j)} {e} " in text
        for (terms_out, row), (i, mult, n, d) in zip(got, terms, strict=True):
            assert row == i
            code = sum(64**(8-order.index(x)) for x in mult)
            w = sp.cancel(D*rational(n, d)/(den[i].subs(r, 1) if on else den[i]))
            assert [(b+code, c) for b, c in coefficients(w)] == terms_out
        print(name, "power", e, "with", len(got), "multipliers verified")

off, on = dependencies
assert off & on == {47, 49, 56, 178, 179}
assert off - on == {79, 188}
assert on - off == {43, 187, 198, 213}
print("Stage 37 comparisons used by the witnesses: 7 off, 9 on, 5 shared")
print("685 numerator terms in the 11 stage 37 rows, including 426 in rows 56, 178, and 179")
