"""Exact scalar, cylindrical and drift identities in the spherical paired-norm proof."""
import sympy as s
def check(name,expr):
    assert s.factor(s.simplify(expr))==0,(name,s.factor(expr))
    print(name,"PASS")

x,y,h=s.symbols("x y h",real=True)
def op(f,u):
    return s.diff((1-u**2)*s.diff(f,u),u)+6*f
P=(3*x**2-1)/2
Q=P*s.log((1+x)/(1-x))/2-3*x/2
check("second-degree polynomial mode",op(P,x))
check("logarithmic mode",op(Q,x))
check("Wronskian",P*Q.diff(x)-Q*P.diff(x)-1/(1-x**2))
n=s.symbols("n",integer=True,nonnegative=True)
for e in (-1,1):
    # The coefficient in degree n receives entries only from degrees n, n+1.
    check("diagonal recurrence at "+str(e),-n*(n-1)-2*n+6-(6-n*(n+1)))
    check("off-diagonal recurrence at "+str(e),-2*e*(n+1)*n-2*e*(n+1)+2*e*(n+1)**2)
    check("expanded recurrence at "+str(e),
          op((x-e)**5,x).subs(x,h+e).expand()-((6-5*6)*h**5-2*e*25*h**4))
lam,mu,b,c=s.symbols("lambda mu b c",nonzero=True)
N=mu+b*x*x
check("integrated volume primitive",s.diff(x/s.sqrt(N),x)-mu/N**s.Rational(3,2))
yin=lam*x/(mu*s.sqrt(N))+c
check("inverse quadratic with shift",1/mu-b*mu*(yin-c)**2/lam**2-1/N)
check("shift obstruction",s.expand(op(1/mu-b*mu*(y-c)**2/lam**2,y)).coeff(y,1)-8*b*mu*c/lam**2)

# Spherical volume determinant, including arbitrary radial and angular phase derivatives.
r,k,ell=s.symbols("r k ell",positive=True)
Nf=s.Function("N")(x); yf=s.Function("Y")(x); pf=s.Function("psi")(x)
th=s.symbols("theta",real=True)
rad=r*s.sqrt(Nf)
jac=s.Matrix([rad,k*th+ell*s.log(r)+pf,yf]).jacobian([r,th,x])
check("paired spherical volumes with drift",rad**2*jac.det()/r**2-k*Nf**s.Rational(3,2)*yf.diff(x))

# Square roots of U and V in the constant-norm chart.
u,v=s.symbols("u v",positive=True)
a,k,ell,psi=s.symbols("a k ell psi",nonzero=True)
M=s.Matrix([[1,0,0],[0,a*u/v,0],[ell*v,psi*u*v,k*v/u]])
def sq(A):
    return sum(q*q for q in A)
check("constant-norm trace and reciprocal trace with drift",
      sq(M)-(a*k)**2*sq(M.inv()) - (1-(a*k)**2+ell**2*(v*v-a*a*u*u)))
t,nu,nu0=s.symbols("t nu nu0",real=True)
W=mu+nu*t*t
j=s.Function("j")(t)
F=s.Matrix([[mu/s.sqrt(W),0,nu*t/s.sqrt(W)],
            [(ell*W-t*j)/s.sqrt(W),k*s.sqrt(W),j/s.sqrt(W)],
            [0,0,nu0]])
H=F.T*F
check("forward trace in cylindrical frames",
      W*s.trace(H)-(mu**2+nu**2*t*t+k**2*W**2+(ell*W-t*j)**2+j**2+nu0**2*W))
work=-t*H[0,1].diff(t)+2*H[0,1]+H[2,1].diff(t)
check("angular work contraction",work-k*(2*ell*mu+(1+t*t)*j.diff(t)-t*j))
b1,b2=s.symbols("b1 b2",real=True)
jc=b1*s.sqrt(1+t*t)+b2*t
check("integrated angular work",(1+t*t)*jc.diff(t)-t*jc-b2)
for e in (-1,1):
    # At the two ends j/t tends to b2 + e*b1. This is the exact order-four coefficient.
    jover=b2+e*b1
    check("quartic coefficient on end "+str(e),
          s.limit((k*k*W**2+(ell*W-t*(jover*t))**2+(jover*t)**2)/t**4,t,s.oo)
          -(k*k*nu**2+(ell*nu-b2-e*b1)**2))
