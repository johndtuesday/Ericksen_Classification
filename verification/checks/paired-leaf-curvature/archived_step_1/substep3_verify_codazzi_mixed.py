"""Exact symbolic verification of paired Codazzi differences, mixed
normal-evolution differences, and their pressure-normal simplifications.
No assumption of spatially homogeneous metric factors is made.

Run: python verify_codazzi_mixed.py
"""
import sympy as s

A,B,N,U,V,W,Z,d0,d1,d2 = s.symbols('A B N U V W Z d0 d1 d2', positive=True)
ax,ay,bx,by,ux,uy,vx,vy,nx,ny = s.symbols('ax ay bx by ux uy vx vy nx ny')
wx,zy = s.symbols('wx zy')
r0 = s.sqrt(d0)
k = -(U+V)/(2*N)
hk = -(d1*U+d2*V)/(2*r0*N)

# Here a_i,b_i are derivatives of log A and log B.
dxk = -(ux+vx)/(2*N)+(U+V)*nx/(2*N**2)
dyk = -(uy+vy)/(2*N)+(U+V)*ny/(2*N**2)
dxhk = -(d1*ux+d2*vx)/(2*r0*N)+(d1*U+d2*V)*nx/(2*r0*N**2)
dyhk = -(d1*uy+d2*vy)/(2*r0*N)+(d1*U+d2*V)*ny/(2*r0*N**2)
m=A*A*ay/B**2
h=B*B*bx/A**2
C1=wx-dxk-ay*W+(ax-bx)*k-m*Z
Ch1=(d1/r0)*wx-dxhk-ay*(d1/r0)*W+(ax-bx)*hk-(d1/d2)*m*(d2/r0)*Z
C2=zy-dyk-bx*Z+(by-ay)*k-h*W
Ch2=(d2/r0)*zy-dyhk-bx*(d2/r0)*Z+(by-ay)*hk-(d2/d1)*h*(d1/r0)*W
D1=s.factor(Ch1-d1/r0*C1)
D2=s.factor(Ch2-d2/r0*C2)
expect1=-(d1-d2)/(2*r0*N)*(vx+2*bx*V)
expect2=(d1-d2)/(2*r0*N)*(uy+2*ay*U)
# Because n_x/N = -(a_x+b_x), n_y/N = -(a_y+b_y).
assert s.simplify((D1-expect1).subs({nx:-N*(ax+bx)}))==0
assert s.simplify((D2-expect2).subs({ny:-N*(ay+by)}))==0
print('PASS general paired Codazzi => d_x(B² V)=0 and d_y(A² U)=0')

# Exact paired mixed normal-evolution subtractions with full Lie derivatives.
Ut,Vt,Nt,HM=s.symbols('Ut Vt Nt HM')
kd=-(Ut+Vt)/(2*N)+(U+V)*Nt/(2*N**2)
hkd=-(d1*Ut+d2*Vt)/(2*r0*N)+(d1*U+d2*V)*Nt/(2*r0*N**2)
Qx=V/B**2;Py=U/A**2
E=kd-Qx*Z-Py*W-N*k*(W/A**2+Z/B**2)+HM
Eh=hkd-Qx*(d2/r0)*Z-Py*(d1/r0)*W-N*hk*(W/A**2+Z/B**2)+r0*HM
TU=Ut/N-U*Nt/N**2+U*(W/A**2-Z/B**2)
TV=Vt/N-V*Nt/N**2+V*(Z/B**2-W/A**2)
assert s.simplify(Eh-d1/r0*E-((d1-d2)*TV/2+(d0-d1)*HM)/r0)==0
assert s.simplify(Eh-d2/r0*E-(-(d1-d2)*TU/2+(d0-d2)*HM)/r0)==0
print('PASS general paired mixed normal evolution => two shear transport equations')

# The elliptic combinations have positive shear coefficients in each ordering.
r=s.symbols('r',positive=True)
lam_hi=r/s.Integer(6)
lam_lo=1/(6*r)
assert s.simplify(r-3*lam_hi-r/2)==0
assert s.simplify(3-lam_hi/r-s.Rational(17,6))==0
assert s.simplify(3-lam_lo*r-s.Rational(17,6))==0
assert s.simplify(1/r-3*lam_lo-1/(2*r))==0
print('PASS spectral elliptic forcing signs')
