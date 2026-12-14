from pathlib import Path
import sys,itertools,subprocess
import sympy as S
x,y,z=S.symbols('x y z',nonzero=True,real=True)
p,r,a,b,c=S.symbols('p r a b c')
v=S.Matrix([x,y]);K=S.diag(a,b);N=S.Matrix([[c,p],[p,r]])
U,V,d=S.symbols('U V d')
Q=N-d*K+V*v*v.T
M=Q.row_join(V*v).col_join((V*v.T).row_join(S.Matrix([[V-d*U]])))
assert S.expand(M.det()-(Q.det()*(V-d*U)-V**2*(v.T*Q.adjugate()*v)[0]))==0
print('Schur complement of h - d g: cleared polynomial identity verified with symbolic coefficients.')
H=S.Matrix([[a,b],[b,-a]])
assert S.simplify(H.det()+a*a+b*b)==0
assert S.Matrix([[H[1,0],-H[0,0]],[H[1,1],-H[0,1]]]).det()==H.det()
print('Two divergence symbols and one curl: the prolongation determinant equals det(H); whitened trace-free kernel has det(H)=-(a^2+b^2).')
d1,d2,d3=S.symbols('d1 d2 d3',nonzero=True,positive=True)
G=S.diag(d1,d2,d3); A=S.Matrix([[1,1,1],[d1,d2,d3],[1/d1,1/d2,1/d3]])
assert S.factor(A.det()*d1*d2*d3-(d2-d1)*(d3-d1)*(d3-d2))==0
w=S.Matrix(S.symbols('w1:4'))
for i,j in itertools.combinations(range(3),2):
 t=G*w-S.I*G.inv()*w
 assert S.simplify(w[i]*t[j]-w[j]*t[i]-(G[j,j]-G[i,i])*(1+S.I/(G[i,i]*G[j,j]))*w[i]*w[j])==0
print('Three-force Vandermonde and six-energy complex cubic: all factors agree in characteristic zero.')
