"""Check a good fixed-angle section for each positive simple spectrum (Appendix J.5)."""
import json
from pathlib import Path
import sympy as sp

data = json.loads((Path(__file__).parent / "certificates/forms.json").read_text())
s, u, a = sp.symbols("s u a")
field = sp.QQ.frac_field(s, u, a)
units = {s, u, s - 1, u - 1, s - u}

def polynomial(text):
    return sp.sympify(text.replace("^", "**"), locals={"s": s, "u": u, "a": a})

def form(name):
    numerator, denominator = map(polynomial, data["forms"][name])
    return field.from_sympy(numerator) / field.from_sympy(denominator)

def leading(expr):
    return sp.Poly(expr, a).LC()

B, C, k, obstruction = map(form, ["B", "C", "k", "obstruction"])
assert k**2 - B*k + C == obstruction
for factors in data["factors"].values():
    for factor in factors:
        coefficient = leading(polynomial(factor))
        assert coefficient != 0
        assert all(p in units or -p in units for p, _ in sp.factor_list(coefficient)[1])
num, den = map(polynomial, data["forms"]["obstruction"])
assert sp.degree(num, a) == sp.degree(den, a)
assert sp.expand(leading(den) - s**4*u**2*(s-1)**2*(s-u)**2*(u-1)**2) == 0
expected = 4*s**2*(u-1)**2 / (9*u**2*(s-1)**2)
assert sp.cancel(leading(num) / leading(den) - expected) == 0
print("One ordinary point exists on each cylinder line at every admissible spectrum.")
