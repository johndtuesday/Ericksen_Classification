"""Independent exact exterior-curvature check and a physical cone control."""
from state import *

ell = sp.Symbol("ell")
weights = tuple(di/(di+ell) for di in d)
flat_g = raw_equations((1,1,1))[3:6]
flat_c = raw_equations(d)[9:12]
middle = raw_equations(weights)[9:12]
gaps = (d[0]-d[1],d[0]-d[2],d[1]-d[2])
X = (ell*gaps[0]*gaps[1]*x[6]**2/(4*d[1]*d[2]*(d[0]+ell)),
     ell*gaps[0]*gaps[2]*x[4]**2/(4*d[0]*d[2]*(d[1]+ell)),
     ell*gaps[1]*gaps[2]*x[2]**2/(4*d[0]*d[1]*(d[2]+ell)))
mix = sp.Matrix([[-1,1,3],[-1,-3,-1],[3,1,-1]])
for n,(_,j) in enumerate(pairs):
    lhs = middle[n]/weights[j]-flat_g[n]-ell*flat_c[n]/d[j]
    assert sp.cancel(lhs-(mix*sp.Matrix(X))[n])==0
assert mix.det()==16
print("All three harmonic sectional identities. Twist-square coefficient determinant",mix.det(),flush=True)

# Cylindrical ray: x=A1=-1/r is the sole nonzero bracket entry.
engine=StateSystem(d)
substitutions=dict.fromkeys((*x,*q,*t),0)
substitutions[x[1]]=x[1]
lower,third,fields=engine.expressions(substitutions)
assert list(simplify(lower))==[0]*11
assert list(simplify(third))==[0]*45
for i,field in enumerate(fields):
    expected=sp.zeros(17,1)
    if i==0:
        expected[1]=x[1]**2
    assert simplify(field-expected)==sp.zeros(17,1)
print("Cylinder is an invariant line over C, with all three sectional defects zero.")
