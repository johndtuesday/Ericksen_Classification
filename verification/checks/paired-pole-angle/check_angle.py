"""Exact symbolic checks of the paired-pole pressure and characteristic formulas."""
import sympy as S
x,y,z,l,ph,u = S.symbols('x y z l ph u',real=True)
I = S.I
def zero(expr):
    expr = S.simplify(S.expand(expr))
    assert expr == 0, expr

# Use unrelated tensor components to check the location and sign of every
# discarded axial derivative in the source Cartesian double divergence/curl.
a,b,c,d,g,t = [S.Function(k)(x,y,z) for k in ('a','b','c','d','g','t')]
T = S.Matrix([[c+a,b,d],[b,c-a,g],[d,g,t]])
xyz = (x,y,z)
j = S.Matrix([sum(T[i,k].diff(xyz[k]) for k in range(3)) for i in range(3)])
div = sum(j[i].diff(xyz[i]) for i in range(3))
curl = j[1].diff(x)-j[0].diff(y)
Dxy=lambda w:w.diff(x)-I*w.diff(y)
zero(div+I*curl-Dxy(Dxy(a+I*b)) -
     (c.diff(x,2)+c.diff(y,2)+2*d.diff(z,x)+2*g.diff(z,y)+t.diff(z,2)) -
     I*(g.diff(z,x)-d.diff(z,y)))
print('PASS full Cartesian divergence and axial curl, including trace and mixed terms')

# Polar representation without substituting a test solution.
U=S.Function('U')(l,ph)
D=lambda w:w.diff(l)-I*w.diff(ph)
Cauchy=lambda w:S.exp(-l-I*ph)*D(w)
zero(Cauchy(Cauchy(S.exp(2*I*ph)*U))-S.exp(-2*l)*D(D(U)+2*U))
print('PASS polar conjugation for an arbitrary transverse angle')

w=S.Function('w')(l,ph)
zero(D(D(w)+2*w) -
     (w.diff(l,2)-w.diff(ph,2)+2*w.diff(l))+
     2*I*(w.diff(l,ph)+w.diff(ph)))
print('PASS two real kernel equations')

# Genuine cylinder. Its physical derivative is constant in source and target
# cylindrical frames. The Cartesian relative tensor still varies with angle.
sigma=S.symbols('sigma',nonzero=True,real=True)
A=S.Matrix([[1,0,0],[sigma,1,0],[0,0,1]])
C=A.T*A
assert C.det()==1 and C[:2,:2].det()==1
zero((C[:2,:2]-S.eye(2)).det()+sigma**2)
beta=S.symbols('beta',real=True)
q=S.cos(beta)
director_div=q/u
h=S.Symbol('h0')/u**2
zero(q*h.diff(u)+2*h*director_div)
print('PASS cylinder control and inverse-square own-line amplification')

# The qualitatively slow drift passes tangent constancy but fails the pressure
# equation even for the real-angle (unit circle) constraint.
v=S.exp(I*S.log(-l))
ratio=S.simplify((D(D(v)+2*v))/v)
zero(ratio - (2*I/l-(1+I)/l**2))
print('PASS slow angular drift residual')
