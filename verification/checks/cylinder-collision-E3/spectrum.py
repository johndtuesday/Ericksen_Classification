"""Check the spectral identities and the parameter coverage of both singular strata."""
import sympy as sy
s,u,b,h=sy.symbols('s u b h')
def check(z): assert sy.cancel(z)==0
n=s*(b+1)*(3*s*b*b+s*b-b-3)
d=(s*b+1)*(3*s*b*b-s*b+b-3)
e3=s*s*(u-1)*b**3-s*(s*u+4*s-4*u-1)*b*b/3-(s*s+4*s*u-4*s-u)*b/3+s-u
check(3*e3-(d*u-n))
check(sy.resultant(d/3,-n/3,b)+64*s**5*(s-1)**5/81)
sg=u-1;gap=s-u;H=sg*gap
gp=s*sg*b+gap;gm=s*sg*b-gap
D=s*H*b*b-(s-1)*(s-u*u)*b/3-H
c=gap*b-sg
r=s*b*b;t=(s+1)*b
cross=3*r*r-(r+1)*t-10*r+3
ordinary={x:y for x,y in [
    (gp,8*b*s*(s-1)*(r-1)/d),
    (gm,2*b*s*(b+1)*(s-1)/(3*r-s*b+b-3)),
    (D,4*b*s*(s-1)**2*(r-1)*(3*r+s*b-b-3)/(3*(s*b+1)*d)),
    (c,(s-1)*cross/d),
    (u-1,(s-1)*(5*r+t-3)/d),
    (s-u,b*s*(s-1)*(3*r-t-5)/d),
    ((s-1)*gp/(3*D),2*(s*b+1)/(3*r+s*b-b-3)),
    (gm*gp/(3*u*b*D),4*(s*b+1)**2/(3*r+s*b-b-3)**2)
]}
for f,v in ordinary.items():check(f.subs(u,n/d)-v)
check((n/d).subs(s,1/b**2)+1/b)
# Derive the inverse parameter at K=0. Finite admissible chart has b*(b+1) nonzero.
disc=sy.discriminant(cross,s)
check(disc-b*b*(b+1)**2*(b*b+30*b+1))
w=(2*b*b*(3*b-1)*s-(b*b+10*b+1))/(b+1)
check((w*w-b*b-30*b-1)*(b+1)**2-4*b*(3*b-1)*cross)
B=-2*(h-15)/((h-1)*(h+1))
S=-(h-1)*(h+1)**2*(3*h+11)/(2*(h-15)**2*(h-7))
U=4*(h-1)*(h+1)/((h-15)*(h-7))
for x in [cross,3*e3,w-1-h*b]:check(x.subs({s:S,b:B,u:U},simultaneous=True))
def rem(x):
    return sy.rem(sy.cancel(x).as_numer_denom()[0],cross,s)
for x,v in [(b,B),(s,S),(u,U)]:
    check(rem((x-v.subs(h,(w-1)/b)).subs(u,n/d)))
print('Spectral parametrizations, common root, pivot identities and inverse map verified.')
# Next divisor. After removing the explicit square, its discriminant in u is a conic in r,t.
I=s**3+s*s*u*u+8*s*s*u-10*s*s-10*s*u*u+8*s*u+s+u*u
e4=s*s*(s-u)*(u-1)*b**4-s*(s-1)*(s*u+4*s-4*u*u-u)*b**3/4-I*b*b/4-(s-1)*(s*u-4*s+4*u*u-u)*b/4+(s-u)*(u-1)
check(16*sy.discriminant(e4,u)-(s-1)**2*(r-1)**2*((t-4*(r+1))**2-36*r))
print('The E4 discriminant identity also passed.')
