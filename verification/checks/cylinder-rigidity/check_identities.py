#!/usr/bin/env python3
"""Exact arbitrary-spectrum checks for the local cylindrical-limit argument."""

import sympy as sp


def zero(expression):
    assert sp.cancel(expression) == 0


r, z = sp.symbols("r z", positive=True)
alpha, d, beta, p = sp.symbols("alpha d beta p", nonzero=True)
F, A, J = sp.symbols("F A J")
Cperp = sp.Matrix([[alpha + beta*p**2, beta*p], [beta*p, beta]])
forward = (alpha-d)*A + (beta*(1+p**2)-d)*F + beta*p*J
inverse = (beta*(alpha-d)-p**2/alpha)*A + (beta*alpha-1/beta)*F + p*J/alpha
zero((inverse-d*forward-Cperp.__sub__(d*sp.eye(2)).det()*(A+F)).subs(d, 1/(alpha*beta)))
print("Both traces cancel with coefficient equal to the product of the two axial spectral gaps")

profile = sp.Function("A0")(z)
phase = sp.Function("B0")(z)
axial = sp.Function("g")(r)
K = (beta*(1+p**2)-alpha)/(2*beta*p)
f = profile/r
eta = K*profile/r**2 + phase
relative_beta = 2*beta*f/r
delta_Nrr = 2*alpha*sp.diff(f, r)
delta_Nrz = alpha*sp.diff(f, z)+d*sp.diff(axial, r)
zero(sp.diff(r**3*(relative_beta*p/r + beta*sp.diff(eta, r)), r))
zero(sp.diff(r**3*(sp.diff(eta, r)/alpha - p*delta_Nrr/(r*alpha**2)), r))
axial_inverse = sp.diff(eta, z)/d - p*delta_Nrz/(r*alpha*d)
zero(d*sp.diff(axial_inverse, z) - (K-p)*sp.diff(profile, z, 2)/r**2 - sp.diff(phase, z, 2))
axial_forward = sp.diff(eta, z)
zero(sp.diff(axial_forward, z) - K*sp.diff(profile, z, 2)/r**2 - sp.diff(phase, z, 2))
Crr = delta_Nrr + r*p**2*relative_beta/r + 2*beta*p*r*sp.diff(eta, r)
Ctheta = relative_beta
Crz = delta_Nrz + beta*p*r*sp.diff(eta, z)
zero(Crr + 2*beta*profile/r**2)
zero(sp.diff(Crr, r)+(Crr-Ctheta)/r)
zero((sp.diff(Crz, r)+Crz/r) -
     (d*(sp.diff(axial, r, 2)+sp.diff(axial, r)/r)+2*beta*p*sp.diff(phase, z)))
print("Both linearized longitudinal laws and the transverse forward force passed")

a, c, E, b, H, J2, Ep, bp = sp.symbols("a c E b H J2 Ep bp")
# Compute coefficients from first derivatives of the two quotient metrics.
# Quantities omitted from these truncated inputs cannot contribute at the tested order.
R = r*(1+H*r**2)
Rr = sp.diff(R, r)
Zr = E*r
Zz = 1+Ep*r**2/2
phi_r = p/r+2*J2*r
phi_z = b
nrr = alpha*Rr**2+d*Zr**2
nrz = d*Zr*Zz
nzz = d*Zz**2
angular = beta*(R/r)**2
trace = nrr+nzz+angular*(1+r**2*(phi_r**2+phi_z**2))
zero(sp.expand(R/r*Rr*Zz).coeff(r, 2)-(4*H+Ep/2))
zero(sp.expand(trace).coeff(r, 2).subs(Ep, -8*H) -
     ((6*alpha+2*beta*(1+p**2)-8*d)*H+d*E**2+beta*(b**2+4*p*J2)))
detN = sp.expand(nrr*nzz-nrz**2)
inv_rr = sp.series(nzz/detN, r, 0, 3).removeO()
inv_rz = sp.series(-nrz/detN, r, 0, 2).removeO()
inv_zz = sp.series(nrr/detN, r, 0, 1).removeO()
zero(inv_rr-(1-6*H*r**2)/alpha)
zero(inv_rz+E*r/alpha)
zero(inv_zz-1/d)
forward_debt = 4*sp.expand(r**3*angular*phi_r).coeff(r, 4)/beta+bp
inverse_debt = 4*sp.expand(r**3*(inv_rr*phi_r+inv_rz*phi_z)).coeff(r, 4)+bp/d-p*Ep/alpha
zero(forward_debt-(8*(p*H+J2)+bp))
zero(inverse_debt-(4*(2*J2-6*p*H-E*b)/alpha+bp/d-p*Ep/alpha))
combined = inverse_debt.subs({bp: -8*(p*H+J2), Ep: -8*H})*alpha/4
zero(combined-(2*(1-alpha/d)*J2-(4+2*alpha/d)*p*H-E*b))
print("Volume, trace and both longitudinal debts through the first inward correction passed")

M = sp.Matrix([[a+c*p**2-1, c*p], [c*p, c-1]])
Delta = (a-1)*(c-1)-c*p**2
ell = sp.Matrix([E+c*p*b, c*b])
zero(M.det()-Delta)
zero((nrz+angular*r**2*phi_r*phi_z).expand().coeff(r,1)/d -
     (E+beta*p*b/d))
zero((angular*r*phi_z).expand().coeff(r,1)/d-beta*b/d)
zero((nzz+angular*r**2*phi_z**2).expand().coeff(r,2)/d-(Ep+beta*b**2/d))
volume_H = -((ell.T*M.adjugate()*ell)[0]-Delta*c*b**2)/(8*Delta)
trace_J2 = -((6*a+2*c*(1+p**2)-8)*volume_H+E**2+c*b**2)/(4*c*p)
P = sp.Poly(sp.cancel((-8*c*p*Delta)*(
    2*(1-a)*trace_J2-(4+2*a)*p*volume_H-E*b)), E, b)
L = -3*a**2+a*c*p**2+3*a*c+3*a+c*p**2-3*c
zero(P.coeff_monomial(E*b)-2*c*p*L)
zero(P.coeff_monomial(b**2)+c*(a-1)*L)
cross_zero = 3*(a-1)*(a-c)/(c*(a+1))
zero(L.subs(p**2, cross_zero))
zero((P.coeff_monomial(E**2)+4*(a-c)*Delta).subs(p**2, cross_zero))
print("The inward binary quadratic stays nonzero at every real mixed simple cylinder")
