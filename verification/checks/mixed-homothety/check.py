"""Exact checks for the off-pole phase symbol and spherical energy identity."""
import sympy as s
a, b = s.symbols("a b", positive=True)
symbol = s.Matrix([[1,0,0,1],[a,0,0,b],[0,1,-1,0]])
assert symbol * s.Matrix([0,1,1,0]) == s.zeros(3,1)
assert s.factor(symbol[:,[0,1,3]].det()) == a-b
print("PASS: phase div-div-curl symbol and one free slot")
u,v,d = s.symbols("u v d", nonzero=True)
A,B,D,c1,c2 = s.symbols("A B D c1 c2", real=True)
H = s.Matrix([[A,B],[B,D]])
q = s.Matrix([c1,c2])
C = s.BlockMatrix([[s.Matrix([[v/u]]), (v/s.sqrt(u))*q.T],
                   [(v/s.sqrt(u))*q, H]]).as_explicit()
assert s.simplify((C-d*s.eye(3)).det()-(v/u-d)*(H-d*s.eye(2)).det()
                  +(v*v/u)*(q.T*(H-d*s.eye(2)).adjugate()*q)[0]) == 0
print("PASS: exact Schur determinant used in the two-zoom identity")
th, ph, w = s.symbols("theta phi omega", real=True)
f = s.Function("f")(th, ph)
k = s.Function("k")(ph)
fth, fph = f.diff(th), f.diff(ph)
op = f.diff(th,2)+s.cot(th)*fth+(1/s.sin(th)**2+w*w)*f.diff(ph,2)+6*f
S = s.sin(th)
energy = S*(6*f*f-fth*fth+(1/S**2+w*w)*fph*fph)/2
lhs = S * op * fph
rhs = s.diff(S*fth*fph,th)+s.diff(energy,ph)
assert s.trigsimp(lhs-rhs) == 0
print("PASS: angular multiplier divergence and energy boundary terms")
