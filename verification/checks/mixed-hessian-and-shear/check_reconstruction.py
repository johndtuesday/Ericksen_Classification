"""Exact checks for the two-ruler examples and the one-twist mixed derivative."""
import sympy as s
X,Y,k,y=s.symbols('X Y k y', real=True)
res=-2*X*(X+1)-2*Y*(Y-1)+(X-Y+1)*(X-Y-1)
assert s.expand(res+(X+Y-1)**2+4*X)==0
assert s.expand(res+(X+Y+1)**2-4*Y)==0
print('PASS: both completed squares of the orbit-Hessian mixed derivative')
F=s.Matrix([[1,k*y,0],[0,1,0],[0,0,1]])
C,B=F.T*F,F*F.T
assert F.det()==1
assert (F.T*B.inv()*F-s.eye(3)).applyfunc(s.simplify)==s.zeros(3)
assert (F.inv()*F.diff(y))[:,1]==s.Matrix([k,0,0])
print('PASS: two rulers on the shear placement and its nonzero connection coefficient')
d1,d2,U,V=s.symbols('d1 d2 U V')
m=s.Matrix([[1,1],[d1,d2]])
assert all(s.simplify(i)==0 for i in m.inv()*s.Matrix([U+V,d1*U+d2*V])-s.Matrix([U,V]))
assert m.det()==d2-d1
print('PASS: two rulers resolve the two shear measurements at distinct stretches')
