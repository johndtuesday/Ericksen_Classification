"""Compare the three Lean polynomials of J.7.4 with the stored denominators.

Run from lean-appendix-j with the verification Python requirements.
The correspondence check uses the registered extraction routine. The
implication from simultaneous zeros is proved independently by Lean.
"""
from ast import literal_eval
from pathlib import Path
import re
import sys
import sympy as sp

if not __debug__:
    raise SystemExit("Run with assertions enabled.")
root = Path(__file__).resolve().parents[1]
archive = root.parent / "verification/checks/cylinder-endpoints-E4"
sys.path.insert(0, str(archive))
from coverend import fails, h, u

source = (root / "AppendixJ/RadixGapData.lean").read_text()
for i, (name, count, mixed) in enumerate([("endC3", 6, 1), ("endC5", 6, 1), ("endC4", 7, 2)]):
    factors = fails(archive / "certificates" / (name + ".json"))
    assert len(factors) == count and sum(u in g.free_symbols for g in factors) == mixed
    expected = sp.Poly(sp.prod(factors), h, u, domain=sp.QQ)
    match = re.search(rf"def d{i} : Form := polynomial (\[.*?\])\n\n", source, re.S)
    assert match, name
    rows = literal_eval(match.group(1))
    poly = sum(c * h**k * u**j for j, row in enumerate(rows) for k, c in enumerate(row))
    actual = sp.Poly(poly, h, u, domain=sp.QQ)
    assert actual and actual.monic() == expected.monic(), name
    print(f"{name} = d{i} up to nonzero content, {count} factors, {mixed} mixed, "
          f"degrees in h and u {actual.degree_list()}.")
print("All three products match. The pairwise identities and elimination are Lean theorems.")
