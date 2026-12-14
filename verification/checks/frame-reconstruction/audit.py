from state import *

model = StateSystem(d)
print('PIVOTS', model.pivots, flush=True)
print('ZERO-BASED ROWS AND COLUMNS',model.pivot_indices,flush=True)
print('FREE SLOTS', model.q_slots, model.t_slots, flush=True)
def all_zero(matrix):
    return all(sp.cancel(v)==0 for v in matrix)

# Riemann symmetries and force closure, checked directly in all 171 raw rows.
full = sp.Matrix(raw_equations(d, full=True))
print('FULL RAW ROWS',full.rows,flush=True)
closed_raw = full.subs(dict(zip(y,model.Y)), simultaneous=True)
assert all_zero(closed_raw)
print('ALL RAW EQUATIONS VERIFIED',flush=True)
lower = simplify(model.lower)
rows = [i for i in range(lower.rows) if lower[i] != 0]
print('LOWER NONZERO ROWS',rows,flush=True)
assert rows == [0, 3, 4, 6, 7, 8, 10]
for j,i,ratio in [(4,0,sp.Rational(1,2)),(7,3,sp.Rational(1,2)),
                  (8,6,(d[0]-d[2])/(d[0]-d[1])),(10,6,-(d[1]-d[2])/(d[0]-d[1]))]:
    assert sp.cancel(lower[j]-ratio*lower[i]) == 0
Q = lower[[0,3,6],:].jacobian(q)
print('LOWER q-COEFFICIENTS',Q.applyfunc(sp.factor),flush=True)
L1 = (d[0]-d[2])*x[2]+(d[0]-d[1])*x[4]
L2 = (d[1]-d[2])*x[2]+(d[0]-d[1])*x[6]
L3 = (d[1]-d[2])*x[4]+(d[0]-d[2])*x[6]
gap = (d[1]-d[2], d[0]-d[2], d[0]-d[1])
for i,j,expected in [(0,0,-4*L3/gap[1]),(1,3,-4*L2/gap[2]),(2,5,-4*L1/gap[1])]:
    assert sp.cancel(Q[i,j]-expected) == 0, (i,j,Q[i,j],expected)
assert all(Q[i,j]==0 for i,j in [(0,3),(0,5),(1,0),(1,5),(2,0),(2,3)])
print('SYMPY',sp.__version__,flush=True)
