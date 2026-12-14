"""Exact characteristic-zero checks for the two positive-spectrum poles.

Run from the publication checkout with the pinned Python requirements.
All arithmetic uses Q[a] modulo the displayed quartic. Every division
checks invertibility in that algebra. The cut is z4 = 0 throughout.
This is an external check. It neither generates nor imports a Lean axiom.
"""
from functools import lru_cache
from itertools import combinations_with_replacement
from math import comb
from pathlib import Path
import sys

import flint
import sympy as sp

if not __debug__:
    raise SystemExit("Use Python without optimization.")
directory = Path(__file__).resolve().parents[2] / "verification/checks/cylinder-collision-E3"
sys.path.insert(0, str(directory))
from circuit import Circuit, RAW, col, rhs, multiply

Poly = flint.fmpq_poly
R = flint.fmpq_mpoly_ctx.get(["a"] + ["x" + str(j) for j in range(17)])
a, *X = R.gens()
zero = R.constant(0)
free = (2, 6, 7, 9, 11, 13, 15)
solved = (3, 5, 8, 10, 12, 14, 16)
pivots = (0, 7, 18, 40, 52, 55, 79)


def inverse(x, mod):
    g, y, _ = x.xgcd(mod)
    assert g == 1 and (x*y) % mod == 1
    return y % mod


def ambient(mod):
    # At the collision s = a^-4, u = -a^-2, h = u + 1.
    def lift(poly):
        return sum((v*a**i for i, v in enumerate(poly.coeffs())), zero)
    divisor = lift(mod)
    root = Poly([0, 1])
    U = -inverse(root**2, mod)
    assert not (U*root**2+1) % mod
    for unit in (U, U-1, U**2-1, U**2-U):
        inverse(unit, mod)
    h, u = sp.symbols("h u")

    def polynomial(e):
        return Poly([flint.fmpq(int(c.p), int(c.q))
                     for c in reversed(sp.Poly(e, u, domain=sp.QQ).all_coeffs())])(U) % mod

    def coefficient(c):
        n, d = sp.cancel(sp.sympify(c).subs(h, u+1)).as_numer_denom()
        return lift((polynomial(n)*inverse(polynomial(d), mod)) % mod)

    blocks = Circuit(coefficient).evaluate(RAW, X)
    Y, E = col(blocks["Y"]), col(blocks["E"])
    values = rhs(Y, E, blocks["J"], blocks["N"], blocks["C"])
    T = multiply(blocks["T"], values)
    vel = [[data.get(i*n+j, zero) % divisor for data, n in ((Y, 9), (E, 6), (T, 2))
            for j in range(n)] for i in range(3)]

    def derivative(p, i):
        return sum((p.derivative(j+1)*v for j, v in enumerate(vel[i]) if v), zero) % divisor

    low = col(blocks["low"])
    residual = multiply(blocks["L"], values)
    seed = [d.get(j, zero) % divisor for d, ix in
            ((low, (0, 3, 4, 6, 7, 8, 10)), (residual, range(45))) for j in ix]
    comm = []
    for i, j, k in ((0, 1, 0), (0, 2, 3), (1, 2, 6)):
        for t in (15, 16):
            comm.append((derivative(vel[j][t], i) - derivative(vel[i][t], j)
                        - sum(X[k+l]*vel[l][t] for l in range(3))) % divisor)
    first = comm + [derivative(p, i) for p in seed for i in range(3)]
    assert len(first) == 162
    yield from seed
    yield from first
    for p in first:
        for i in range(3):
            yield derivative(p, i)


def translate(p, mod):
    # Fix x0=a, x1=1 and x4=0, and write x9=z9-a.
    terms = {}
    for e, c in p.terms():
        i, *ex = e
        if ex[4]:
            continue
        degree = sum(ex[2:])-ex[9]
        if degree > 4:
            continue
        mon = tuple(j for j in range(2, 17) if j != 9 for _ in range(ex[j]))
        for k in range(min(ex[9], 4-degree)+1):
            r = ex[9]-k
            key = tuple(sorted(mon+(9,)*k))
            poly = terms.setdefault(key, Poly([]))
            n = i + ex[0] + r
            poly[n] += (-1)**r * comb(ex[9], k) * c
    terms = {m: q % mod for m, q in terms.items() if q % mod}
    assert () not in terms
    return terms


def add(row, other, scalar, mod):
    if not scalar:
        return
    for m, c in other.items():
        q = (row.get(m, 0) + c*scalar) % mod
        if q:
            row[m] = q
        else:
            row.pop(m, None)


def echelon(rows, mod):
    result = {}
    for raw in rows:
        row = raw.copy()
        while row:
            i = min(row, key=lambda k: (len(k), k))
            if i not in result:
                inv = inverse(row[i], mod)
                result[i] = {m: (c*inv) % mod for m, c in row.items()}
                break
            add(row, result[i], -row[i], mod)
    return result


def reduce_tail(basis, mod):
    # A reduced basis keeps the prolongation sparse.
    for m in sorted(basis, reverse=True):
        row = basis[m]
        for k in list(row):
            if k != m and k in basis:
                assert m < k
                add(row, basis[k], -row[k], mod)
        assert row[m] == 1
    return basis


def graph(rows, mod):
    # Invert the same seven linear rows as in the progression calculation.
    basis = [rows[i].copy() for i in pivots]
    for i, j in enumerate(solved):
        t = next(k for k in range(i, 7) if (j,) in basis[k])
        basis[i], basis[t] = basis[t], basis[i]
        inv = inverse(basis[i][j,], mod)
        basis[i] = {m: (c*inv) % mod for m, c in basis[i].items()}
        for k in range(7):
            if k != i:
                add(basis[k], basis[i], -basis[k].get((j,), 0), mod)
    for j, row in zip(solved, basis, strict=True):
        assert {m: c for m, c in row.items() if len(m) == 1 and m[0] in solved} == {(j,): 1}

    def substitute(state):
        @lru_cache(None)
        def mon(key):
            if len(key) == 1:
                return state[key[0]]
            acc = {}
            for m, c in state[key[0]].items():
                for n, d in mon(key[1:]).items():
                    if len(m)+len(n) <= 4:
                        e = tuple(sorted(m+n))
                        acc[e] = acc.get(e, 0)+c*d
            return {e: r % mod for e, r in acc.items() if r % mod}

        def apply(row):
            acc = {}
            for m, c in row.items():
                add(acc, mon(m), c, mod)
            return acc
        return apply

    state = {i: {} for i in free}
    state.update({i: {} for i in solved})
    for _ in range(3):
        apply = substitute(state)
        updated = {i: {(i,): Poly([1])} for i in free}
        for j, row in zip(solved, basis, strict=True):
            # Reduction.graph always evaluates the tangent at the free
            # variables. Only the nonlinear part uses the preceding state.
            updated[j] = apply({m: -c for m, c in row.items() if len(m) > 1})
            add(updated[j], {m: c for m, c in row.items()
                             if len(m) == 1 and m != (j,)}, -1, mod)
        state = updated
    apply = substitute(state)
    for pivot in basis:
        assert all(len(m) >= 4 for m in apply(pivot))
    for raw in rows:
        row = raw.copy()
        for i, p in zip(solved, basis, strict=True):
            add(row, p, -row.get((i,), 0), mod)
        assert all(len(m) >= 2 for m in row)
        yield apply(row)


def layer(mod):
    print("Coefficient algebra modulo", mod, flush=True)
    rows = [translate(p, mod) for p in ambient(mod)]
    assert len(rows) == 700
    print("700 translated equations, 7 solved variables, 7 free variables", flush=True)
    basis = echelon(graph(rows, mod), mod)
    for _ in range(2):
        def multiples():
            yield from basis.values()
            for row in basis.values():
                for i in free:
                    yield {tuple(sorted(m+(i,))): c for m, c in row.items() if len(m) < 4}
        basis = echelon(multiples(), mod)
    counts = [sum(m not in basis for m in combinations_with_replacement(free, d))
              for d in range(5)]
    assert counts == [1, 7, 12, 13, 6]
    print("Uncovered monomials through degree four", counts, flush=True)
    # Lift only the homogeneous quartic rows. In higher degrees take
    # ordinary multiples without dropping terms.
    top = {m: r for m, r in basis.items() if len(m) == 4}
    for d in (5, 6):
        assert all(len(m) == d-1 for row in top.values() for m in row)
        reduce_tail(top, mod)
        top = echelon(({tuple(sorted(m+(i,))): c for m, c in row.items()}
                       for row in top.values() for i in free), mod)
        universe = set(combinations_with_replacement(free, d))
        assert set(top) <= universe
        assert len(top) == {5: 461, 6: 924}[d]
        print("Degree", d, "rank", len(top), "of", len(universe), flush=True)
        if set(top) == universe:
            reduce_tail(top, mod)
            assert all(row == {m: 1} for m, row in top.items())
            return d
    raise AssertionError("No zero layer")


if __name__ == "__main__":
    for mod in (Poly([9, 0, 26, 0, 9]), Poly([1, 0, 6, 0, 1])):
        print("Zero layer in characteristic zero at degree", layer(mod), flush=True)
