"""Symbolic check of the universal two-ruler diagonal normal-evolution differences."""
import sympy as s
D0,D1,D2,N,Q1,Q2,U,V,Kxx,Kyy=s.symbols('d0 d1 d2 N q1 q2 U V Kxx Kyy', positive=True)
root=s.sqrt(D0)
Kxy=-(U+V)/(2*N)
Lxy=-(D1*U+D2*V)/(2*root*N)
Lxx=D1/root*Kxx;Lyy=D2/root*Kyy
# Difference of the time derivatives/advection of diagonal II, because their d_i/sqrt(d0) factors are fixed.
LHS_x=-2*(V/Q2)*(Lxy-D1/root*Kxy)
LHS_y=-2*(U/Q1)*(Lxy-D2/root*Kxy)
# Differences in the normal-curvature quadratic II q^{-1} II, after axial II squares cancel.
Qdiff_x=root*N*(Lxx**2/(D1*Q1)+Lxy**2/(D2*Q2)) - D1/root*N*(Kxx**2/Q1+Kxy**2/Q2)
Qdiff_y=root*N*(Lyy**2/(D2*Q2)+Lxy**2/(D1*Q1)) - D2/root*N*(Kyy**2/Q2+Kxy**2/Q1)
Dx=s.factor(LHS_x-Qdiff_x)
Dy=s.factor(LHS_y-Qdiff_y)
expected_x=-(D1-D2)/(4*root*N*Q2)*(D1/D2*U**2+3*V**2)
expected_y=+(D1-D2)/(4*root*N*Q1)*(3*U**2+D2/D1*V**2)
assert s.simplify(Dx-expected_x)==0
assert s.simplify(Dy-expected_y)==0
print('PASS pointwise general xx and yy Ricci evolution differences, with arbitrary tangential H_i derivatives and Kxx/Kyy')
# Shear-square tomography is the inverse of a 2x2 indefinite matrix.
r=D1/D2
X=r*U**2+3*V**2;Y=3*U**2+V**2/r
assert s.simplify((3*Y-X/r)/8-U**2)==0
assert s.simplify((3*X-r*Y)/8-V**2)==0
print('PASS shear-square tomography inverse')
