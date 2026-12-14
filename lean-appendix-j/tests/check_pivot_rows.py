"""Recompute the independent cut in characteristic zero from the archived circuit.

This optional calculation uses the sparse polynomial arithmetic of the
registered replay. No output becomes a Lean axiom. All indices start at zero.
"""
import json
from pathlib import Path
import sys

if not __debug__:
    raise SystemExit("Run without optimization.")
root = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(root / "verification/checks/cylinder-angle-relative"))
from symbolic import necessary, jets, LIN, R, A, S, U
from derive import add, sub, mul, scale, substitution, basis, solve, SY

assert LIN == [0, 7, 18, 40, 44, 52, 79] and SY == [32, 35, 53, 80, 113]
s, u, a = map(R, (S, U, A))
m, h = (u-1)/(s-u), (s-1)/(u-1)
p = s*m
r = p*a*a
gp, gm = (s-u)*(r+1), (s-u)*(r-1)
D = s*(s-u)*(u-1)*a*a*a*a-(s-1)*(s-u*u)*a*a/3-(s-u)*(u-1)
one = R(1)
free = [2, 6, 7, 9, 11, 13, 15]
solved = [3, 5, 8, 10, 12, 14, 16]
five = [28, 41, 76, 109, 110]
ids = sorted(set(LIN + five + [156, 51, 55, 178] + SY + [192]))
raw = {i: jets(v) for i, v in necessary(ids).items()}


def combine(*terms):
    value = {}
    for c, row in terms:
        value = add(value, scale(row, c))
    return value


def same(x, y):
    assert not sub(x, y, one)


def axis(i):
    return {(i,): one}


def square(x):
    return mul(x, x)


z = [axis(i) for i in range(17)]
first = combine((a*a, z[3]), (a, z[6]), (a, z[10]), (m, z[7]), (m, z[11]))
delta = combine((one, z[10]), (-3*a, z[11]), (-one, z[15]))
b = scale(z[16], h)
profile = [
    scale(first, -4),
    combine((4*a, delta), (-8*a*a, z[12]), (4*a, z[14]), (-2*a, b), (-8, first)),
    combine((16*a, first), (4*m, delta), (-4*m, z[14])),
    combine((2*p*a*(r+3), z[8]), (-2*(3*r+1), z[5]), (-2*p*a*h, z[13])),
    scale(combine((p*a*h, z[13]), (p*a*(r-1), z[8]), (r-1, z[5])), -2*u*h*m),
    combine((6*p*a, b), (-2*p*a*(3*r+7), z[14]), (2*(11*r+1), z[12]), (-4*p*a, delta)),
    combine((-12*a*a, z[12]), (-3*a, b), (-2*a*(2*r-3), z[14]), (10*a, delta), (-12, first)),
]
profile[-1] = scale(profile[-1], 2)
for i, w, expected in zip(LIN, [one, one, one, p, p, p, one], profile, strict=True):
    same(scale(raw[i][0], w), expected)
print("Seven linear profiles match the translated rows.", flush=True)

# Solve for the tangent without making any intermediate pivot assumptions.
g = {i: axis(i) for i in free}
g[10] = combine((3*a, z[11]), (one, z[15]))
g[3] = scale(combine((a, z[6]), (a, g[10]), (m, z[7]), (m, z[11])), -1/(a*a))
g[8] = scale(z[13], -h/(2*(r-1)))
g[5] = scale(g[8], a*p)
g[12], g[14], g[16] = {}, {}, {}
apply = substitution(g)
assert all(not apply(L) for L, _, _ in raw.values())
lin = {i: {k: v for k, v in raw[i][0].items() if k[0] in solved} for i in ids}
matrix = basis({i: lin[i] for i in LIN})
assert len(matrix) == 7
wt = {i: solve(matrix, lin[i]) for i in ids}


def project(i, parts):
    return combine((one, parts[i]), *((-v, parts[j]) for j, v in wt[i].items()))


assert all(not project(i, {k: raw[k][0] for k in ids}) for i in ids)
quad = {i: apply(raw[i][1]) for i in ids}
q = {i: project(i, quad) for i in ids}
off = {j: {} for j in g}
for j in solved:
    off[j] = combine(*[(-v, quad[i]) for i, v in solve(matrix, axis(j)).items()])
use = substitution(off)
assert all(not add(use(raw[i][0]), quad[i]) for i in LIN)
print("Tangent, linear cancellations, and second-order graph verified.", flush=True)

# Six forms need no pivot subtraction. For the other three, compare
# the coefficients of the unscaled rows 40 and 44 with the Lean formulas.
# Independently test the cancellation on the cut before substitution.
assert not (p+1-u*(m+1)) and not (m+1-h*m)
assert all(not wt[i] for i in [156, *five])
corrections = {
    51: (R(0), 1/p),
    55: (u*(r-1)*(r-1)/(2*a*s*(r+1)), (5*r*r+10*r+1)/(2*a*p*h*(r+1))),
    178: ((-r*r+6*r+11)/(4*(r+1)), -(r-1)*(r-1)/(4*(p+1)*(r+1))),
}
for i, (b40, b44) in corrections.items():
    assert not (set(wt[i]) - {40, 44})
    assert not (wt[i].get(40, R(0))-b40) and not (wt[i][44]-b44)
    assert not combine((one, raw[i][0]), (-b40, raw[40][0]), (-b44, raw[44][0]))
    same(q[i], combine((one, quad[i]), (-b40, quad[40]), (-b44, quad[44])))
print("Six zero corrections and the corrections by rows 40 and 44 agree.", flush=True)

same(q[156], scale(square(z[13]), 8*a*u*(s-1)*(s-1)/((u-1)*gm)))
W = add(z[7], z[11])
v = m/(a*a)
cols = [square(z[6]), scale(mul(z[6], W), m/a), scale(square(W), m),
        scale(mul(W, z[11]), m), scale(mul(W, z[15]), m/a)]
block = [[-5, 5, 4, -1, 1], [-2, -1, v-1, 0, 0], [5, -1, -(1+v), 5, 1],
         [30, -9, 4-9*v, 38, 13], [-30, 29, 3+4*v, -18, -3]]
for i, factor, row in zip(five, [4*a, 4, 4, 4, 4*a], block, strict=True):
    same({k: c for k, c in q[i].items() if 13 not in k},
         scale(combine(*zip(row, cols, strict=True)), factor))

# At row 51, after z13 and z6, the allowed residuals are precisely
# multiples of W squared, W z11 and W z15.
L = add(z[11], scale(z[15], 1/(2*a)))
rest = sub({k: c for k, c in q[51].items() if 13 not in k and 6 not in k},
           square(L), 32*gm/((u-1)*s))
solve(basis({0: square(W), 1: mul(W, z[11]), 2: mul(W, z[15])}), rest)
plane = {i: axis(i) for i in free}
plane[6], plane[13] = {}, {}
plane[7] = scale(z[15], 1/(2*a))
plane[11] = scale(plane[7], -1)
restrict = substitution(plane)
lead = -u*(r-1)/(a*s)
head = 3*D/((s-1)*(s-u)*(r+1))
tail = (r-1)*(s-u)/((s-1)*u*a*a)
conic = combine((head, square(z[2])), (2, mul(z[2], z[15])), (tail, square(z[15])))
same(restrict(q[55]), combine((lead, conic), (4*lead*(r-1)/(r+1), square(z[9]))))
same(restrict(q[178]), combine(((r+3)/2, conic), (2*(r*r+26*r+21)/(r+1), square(z[9]))))
print("Nine quadratic profiles verified, including the two-row elimination of z9.", flush=True)

# For the six rows used to form the cubic, compare the solution of the
# linear system with explicit multiples of the unscaled pivots. This is
# an independent calculation on the cut, outside the Lean proof.
t = (p+1)/(r-1)
cubic_weights = {
    32: {}, 35: {}, 53: {},
    80: {0: 12*a, 7: -5*a, 18: R(2)},
    113: {0: -4*(2*a*a+3*m), 7: 17*m, 18: -7*a, 52: 4*m, 79: -3*m},
    192: {0: 8*t*(2*r+1), 7: -t*(31*r+17)/2,
          52: -t*(3*r+1), 79: t*(5*r+3)/2},
}
assert set(cubic_weights) == set(SY + [192])
for i, weights_i in cubic_weights.items():
    assert set(wt[i]) == set(weights_i)
    assert all(not (v-wt[i][j]) for j, v in weights_i.items())
    assert not combine((one, raw[i][0]), *((-v, raw[j][0]) for j, v in weights_i.items()))
    same(q[i], combine((one, quad[i]), *((-v, quad[j]) for j, v in weights_i.items())))
print("Explicit corrections for the six cubic rows match before tangent substitution.")

# The cubic relation is on the full free space. Only then evaluate
# on the binary plane and remove multiples of its conic.
weights = solve(basis({i: q[i] for i in SY}), q[192])
syzygy = {i: -v for i, v in weights.items()}
syzygy[192] = one
assert not combine(*[(v, q[i]) for i, v in syzygy.items()])
plane[9] = {}
restrict = substitution(plane)
b1, b2 = g, off
tangent = substitution(b1)
cub = {}
for i in SY + [192] + LIN:
    _, Q, C = raw[i]
    out = tangent(C)
    for (j, k), c in Q.items():
        out = add(out, scale(add(mul(b1[j], b2[k]), mul(b1[k], b2[j])), c))
    cub[i] = out
full = combine(*[(v, project(i, cub)) for i, v in syzygy.items()])
remainder = restrict(full)
binary = restrict(q[55])
multipliers = []
for exp, i in [((2, 2, 2), 2), ((2, 2, 15), 15)]:
    multipliers.append(remainder.get(exp, R(0))/(lead*head))
    remainder = sub(remainder, mul(binary, z[i]), multipliers[-1])
k = remainder[(15, 15, 15)]/remainder[(2, 15, 15)]
assert set(remainder) == {(15, 15, 15), (2, 15, 15)}
path = root / "verification/checks/cylinder-angle-relative/certificates/forms.json"
archive = json.loads(path.read_text())
for key, v in [("k", k), ("B", 2/head), ("C", tail/head)]:
    assert [str(v.n), str(v.d)] == archive["forms"][key]
print("Full quadratic relation and corrected cubic on the binary plane verified.")

# Only the final multipliers need to specialize. Auxiliary row operations
# in the rational function field need not specialize individually.
permitted = {"s", "u", "s - 1", "u - 1", "s - u", "a"}
permitted.update(*archive["factors"].values())
norm = remainder[(2, 15, 15)]
# Verify the actual homogeneous cubic of the seven-variable comparison
# as well as its normalized binary restriction.
for multiplier, i in zip(multipliers, (2, 15), strict=True):
    full = sub(full, mul(q[55], z[i]), multiplier)
full = scale(full, 1/norm)
assert all(len(mon) == 3 and set(mon) <= set(free) for mon in full)
same(restrict(full), mul(square(z[15]), add(z[2], scale(z[15], k))))
print(f"Normalized cubic on the entire cut verified ({len(full)} nonzero terms).")
coeffs = [v/norm for v in list(syzygy.values()) + multipliers] + [1/(lead*head)]
for row in [*wt.values(), *off.values(), *g.values(), *q.values(), full]:
    coeffs.extend(row.values())
used = set()
for den in {str(v.d): v.d for v in coeffs}.values():
    for f, _ in den.factor()[1]:
        used.add(str(f/f.leading_coefficient()))
assert used <= permitted, sorted(used - permitted)
print("All final multipliers use only the spectrum, chart, and archived factors.")
