"""Optional independent check of the two-coordinate correction on J.5.2.

Run with the publication requirements. The imported table check reconstructs
the equations and the full inverse correction from the archived circuit.
Here we form the correction using just two rows, evaluate the combined
cubic directly, and reduce it modulo the conic. No data are passed to Lean.
"""
if not __debug__:
    raise SystemExit("Run with assertions enabled.")

from check_balance import data, a, m, p, one, zero, indices, X, T, plus, minus
from check_polar import value, correct, apply_candidate, B, D, LIN, gain, slope_den, divisor, N


def evaluate(x, t, reference):
    # Ambient tangent and second displacement use zero-based labels.
    z = {2: x, 3: t/(2*a), 7: t/(2*a), 10: -t/2, 11: -t/(2*a), 15: t}
    r = p*a*a
    f = (x*x*(r*m*p + 11*r + 11*m*p + 1)/(2*p*(m+1))
         + 2*t*t*(r+1)/(a*a*(p+1)))
    g = -x*x*(p+1)*(r-1)*(m*p-1)/(2*p*(m+1))
    U, V = p*f/2, p*g/(2*data.u*data.h*m*(r-1))
    v = {5: (U+(r+3)*V)/(4*(r+1)), 8: ((3*r+1)*V-U)/(4*(r+1)*p*a)}
    for i, term in zip(LIN, (zero, zero, zero, f, g, zero, zero), strict=True):
        L, Q, _ = data.raw[i]
        assert not (value(Q, z)-term), i
        assert not (value(L, v)+term), i
    for j in data.solved:
        assert not (value(data.off[j], z)-v.get(j, zero)), j

    # For each quadratic monomial sum its two mixed products.
    raw = {}
    for i in LIN + indices:
        _, Q, C = data.raw[i]
        raw[i] = value(C, z) + sum((c*(z.get(j, zero)*v.get(k, zero)
                                        + z.get(k, zero)*v.get(j, zero))
                                    for (j, k), c in Q.items()), zero)
    residual = {i: correct(i, raw) for i in indices}
    assert all(not (residual[i]-reference[i]) for i in indices)
    return apply_candidate(residual)


xxx = evaluate(one, zero, X)
ttt = evaluate(zero, one, T)
positive = evaluate(one, one, plus)
negative = evaluate(one, -one, minus)
print("Two-coordinate formula matches the full graph in all four directions.")
xxt = (positive-negative)/2-ttt
xtt = (positive+negative)/2-xxx
q = xxt-B*xxx
amplitude = xtt-D*xxx-B*q
last = ttt-D*q
assert not (divisor*amplitude-gain*slope_den)
assert not (divisor*last-gain*N)
print("Both coefficients of the corrected cubic remainder agree over Q(s,u,a).")
