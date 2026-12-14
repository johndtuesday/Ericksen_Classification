"""Evaluate the eight archived coframe blocks. Coordinates are brackets, q, t."""
from functools import lru_cache
from pathlib import Path
import json
import sympy as sp

ROOT = Path(__file__).resolve().parent
RAW = json.loads((ROOT / "circuit.json").read_text())


class Circuit:
    def __init__(self, coefficient):
        scalars = {s: coefficient(s) for _, _, rows in RAW.values()
                   for _, _, terms in rows for _, s in terms}
        self.data = {name: [(i, j, [(tuple(m), scalars[s]) for m, s in terms])
                             for i, j, terms in rows] for name, (_, _, rows) in RAW.items()}

    def evaluate(self, names, state, velocity=None):
        @lru_cache(None)
        def monomial(m):
            return state[m[0]] * monomial(m[1:]) if m else 1

        @lru_cache(None)
        def term(m):
            if velocity is None:
                return monomial(m)
            return sum((velocity[k] * monomial(m[:i] + m[i+1:])
                        for i, k in enumerate(m) if velocity[k]), 0)

        result = {}
        for name in names:
            block = {}
            for i, j, terms in self.data[name]:
                value = sum((a * term(m) for m, a in terms), 0)
                if value:
                    block.setdefault(i, {})[j] = value
            result[name] = block
        return result


def col(block):
    return {i: row.get(0, 0) for i, row in block.items()}


def multiply(block, vector):
    return {i: sum((a * vector[j] for j, a in row.items() if vector.get(j)), 0)
            for i, row in block.items()}


def segment(vector, base, n):
    return {j: vector.get(base + j, 0) for j in range(n)}


def rhs(y, e, jblock, nblock, cblock):
    result = {}
    for i in range(3):
        a, b = multiply(jblock, segment(y, 9*i, 9)), multiply(nblock, segment(e, 6*i, 6))
        result.update({27*i+k: a.get(k, 0) + b.get(k, 0) for k in a.keys() | b.keys()})
    result.update({81+k: a for k, a in multiply(cblock, e).items()})
    return result
