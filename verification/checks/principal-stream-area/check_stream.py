"""Check transport algebra, a nonzero local director, and shell powers. Python 3/SymPy."""
import sympy as s
def check(a):
    assert s.simplify(a)==0, a
r,k,c=s.symbols('r k c',positive=True)
H,v,K,theta,eps=s.symbols('H v K theta eps', real=True)
reg=(H**2+eps**2)**s.Rational(1,4)
dH=-2*H*theta
dK=v-theta*K
dreg=s.diff(reg,H)*dH
check(dreg+reg*theta-reg*theta*eps**2/(H**2+eps**2))
check(dK-K*dreg/reg-v+K*theta*eps**2/(H**2+eps**2))
a=s.Function('a')(r)
b=k/(2*a); w=c/(r*a)
h=w*(s.diff(b,r)+b/r)-b*s.diff(w,r)
check(h-k*c/(a**2*r**2))
div=s.diff(a,r)+a/r
check(a*s.diff(h,r)+2*h*div)
check(a*s.diff(r*b,r)+r*b*div-k)
check(a*s.diff(w,r)+div*w)
rho=s.sqrt(k*c)/(a*r)
U=r*b/rho
S_z=r*rho*a
check(s.diff(U,r)*S_z-k*r)
print('PASS: smooth regularization, transported helicity, slope, axial force and area Jacobian')
# With v horizontal radial, K abstract. Tests simultaneous zeros, not a director F.
z,R=s.symbols('z R',real=True)
h=z/r**2
K=k*(r**2-R**2)/(2*r)
check(s.diff(h,r)+2*h/r)
check(s.diff(K,r)+K/r-k)
H0=s.symbols('H0',positive=True)
check((s.atan(H0)).diff(H0)-1/(1+H0**2))
delta=r**s.Rational(3,2)
check(delta**s.Rational(3,2)/r**2-r**s.Rational(1,4))
print('PASS: simultaneous-zero transport control and shell exponent')
