#!/usr/bin/env python3
"""Symbolic coefficient checks for the full Case A Euclidean verification draft.

Scope: checks algebraic formulae; it does not verify the geometric existence,
rigid-action normal forms, regularity, or classification conclusions.
Requires sympy. Deterministic, no internet use.
"""
import sympy as sp
s, t, u = sp.symbols('s t u', positive=True, real=True)
G = sp.Function('G')(s,t,u)
A = sp.Function('A')(s,t,u)
D = sp.Function('D')(s,t,u)
q = sp.Function('q')(u)
alpha = sp.Function('alpha')(t,u)
P = u**3-1
Q = P*q-u**2
coords = (s,t,u)
cur = sp.Matrix([[1,0,A], [0,G**2,D], [A,D,A**2+D**2/G**2+1/G**2]])
ref = sp.Matrix([[u**2,0,u**2*A], [0,G**2/u,D/u], [u**2*A,D/u,u**2*A**2+D**2/(u*G**2)+1/(u*G**2)]])
substitutions = [(sp.diff(A,s),q), (sp.diff(A,t),alpha)]
def reduce(expr):
    for old,new in substitutions: expr=expr.subs(old,new)
    return sp.factor(sp.together(expr))
def gamma_u(metric, i, j):
    inv = metric.inv()
    return reduce(sum(inv[2,k]*(sp.diff(metric[k,j],coords[i])+sp.diff(metric[k,i],coords[j])-sp.diff(metric[i,j],coords[k]))/2 for k in range(3)))
tau = (alpha+sp.diff(D,s)-2*D*sp.diff(G,s)/G)/2
ell = sp.diff(D,t)/G-sp.diff(G,u)+A*sp.diff(G,s)-D*sp.diff(G,t)/G**2
expected_cur = [q*G**2,G**2*tau,G**3*ell]
expected_ref = [u**2*(u*q-1)*G**2, G**2*(tau+P*alpha/2), G**3*(ell+G/(2*u))]
for met, expected, label in [(cur,expected_cur,'current'),(ref,expected_ref,'reference')]:
    for ij,value in zip([(0,0),(0,1),(1,1)],expected):
        residual = reduce(gamma_u(met,*ij)-value)
        assert residual==0, (label,ij,residual)
print('PASS: all six Euclidean normal-projection coefficients')

# Independent algebraic checks of Codazzi subtraction.
p = sp.sqrt(u)*G*(q-1/u)
r = tau/u +P*alpha/(2*u)
z = sp.sqrt(u)*(ell+G/(2*u))
C1 = sp.diff(tau,s)+2*sp.diff(G,s)/G*tau-q*sp.diff(G,t)/G
C2 = sp.diff(ell,s)-sp.diff(tau,t)/G-(sp.diff(G,s)/G)*(q*G-ell)
R1 = sp.diff(r,s)+2*sp.diff(G,s)/G*r-(u**2*q-u)*sp.diff(G,t)/G
R2 = sp.diff(z,s)-u**sp.Rational(3,2)*sp.diff(r,t)/G-sp.diff(G,s)/G*(p-z)
identity1 = reduce(sp.expand(R1-C1/u) - (P*alpha*sp.diff(G,s)-Q*sp.diff(G,t))/(u*G))
identity2 = reduce((R2/sp.sqrt(u)-C2) - (2*sp.diff(G,s)/u-P*sp.diff(alpha,t)/(2*G)))
assert identity1==0,identity1
assert identity2==0,identity2
print('PASS: both paired Codazzi differences')

# Gauss: delta of determinant identities (reference det multiplied by u^2).
detS = q*G*ell-tau**2
detT = u*G*(q-1/u)*(ell+G/(2*u)) -r**2
comparison = Q*G*ell+(u**2*q-u)*G**2/2-P*alpha*tau-P**2*alpha**2/4
assert reduce(u**2*detT-detS-comparison)==0
print('PASS: paired Gauss determinant difference')

# Sign and non-cancellation of highest inverse power in the L != 0 branch.
L,H,T0,T1 = sp.symbols('L H T0 T1',real=True)
zeta=sp.symbols('zeta',real=True, positive=True)
tauz=T0+T1/zeta
rational=Q/q*(tauz**2+L**2/(4*zeta**2))+(u**2*q-u)/2*zeta-P*alpha*tauz-P**2*alpha**2/4
c_minus2=sp.simplify(sp.expand(rational).coeff(zeta,-2))
assert sp.simplify(c_minus2-Q/q*(T1**2+L**2/4))==0
print('PASS: inverse-square coefficient in affine-gradient contradiction')
print('WARNING: these checks establish formula identities only, not the full proof.')
