"""Exact symbolic checks for the commuting dilation–rotation reduction."""
import sympy as s

a,b,k,l,x,phi=s.symbols('a b k l x phi',real=True)
A=1-x*x
B=1-(a*x+b)**2
e=s.symbols('e',nonzero=True)
F=s.Matrix([[1,0,0],[0,e,0],[l*s.sqrt(B),phi*s.sqrt(A*B),k*s.sqrt(B/A)]])
v,w=e**2,k**2*B/A
norm=lambda M:s.trace(M.T*M)
assert s.simplify(norm(F)-v*w*norm(F.inv())-(1-v*w)-(1-v)*l*l*B)==0
assert s.factor(s.diff((B-a*a*A),x))==-2*a*b
print('Both constant-norm trace identities checked for constant radial scale.')

r,z,m,n=s.symbols('r z m n',nonzero=True,real=True)
t=s.symbols('t',real=True)
W=m+n*t*t
L=s.Function('L')
radial_angular=k*(l*W-t*L(t))
axial_angular=k*L(t)
cyl_angle=2*radial_angular-t*s.diff(radial_angular,t)+s.diff(axial_angular,t)
expected=k*(2*m*l+(1+t*t)*s.diff(L(t),t)-t*L(t))
assert s.expand(cyl_angle-expected)==0
c,d=s.symbols('c d',real=True)
phase=c*s.sqrt(1+t*t)+d*t
assert s.simplify((1+t*t)*s.diff(phase,t)-t*phase-d)==0
for side in (-1,1):
    T=s.symbols('T',positive=True)
    t0=side/T
    top=k*k*W*W+(l*W-t*phase)**2+phase**2
    got=s.limit(T**4*top.subs(t,t0),T,0,dir='+')
    assert s.expand(got-(k*k*n*n+(l*n-d-side*c)**2))==0
print('Angular pressure and both real leading trace coefficients checked.')
