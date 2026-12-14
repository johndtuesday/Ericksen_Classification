"""Verify the local coordinates in Appendix B and the marked lines in Figures 3 and 15."""
import sympy as sp

def require(name, difference):
    entries = list(difference) if isinstance(difference, sp.MatrixBase) else [difference]
    assert all(sp.simplify(entry) == 0 for entry in entries), name
    print("PASS", name)

u, G = sp.symbols("u G", positive=True)
# Fixed u: (xi,eta)=(xi'/u, sqrt(u)*eta').
inverse = sp.diag(1/u, sp.sqrt(u))
metric = sp.diag(u**2, G**2/u)
require("fixed-level inverse-place metric in primed coordinates",
        inverse.T * metric * inverse - sp.diag(1, G**2))

xi, L, H, H_eta, q, Q, alpha, P, tau1 = sp.symbols(
    "xi L H H_eta q Q alpha P tau1", nonzero=True)
z = L*xi+H
require("paired Codazzi integrates in xi", sp.diff(z, xi)-L)
tau = q*H_eta/(2*L)+tau1/z
require("first Codazzi after L_eta=0", sp.diff(z*tau,xi)-q*H_eta/2)
require("Gaussian curvature in xi", -sp.diff(sp.sqrt(z),xi,2)/sp.sqrt(z)-L**2/(4*z**2))
v = sp.symbols("v", nonzero=True)
tau_v = q*H_eta/(2*L)+tau1/v
gauss = Q/q*(tau_v**2+L**2/(4*v**2))+(u**2*q-u)*v/2-P*alpha*tau_v-P**2*alpha**2/4
require("inverse-square coefficient of the second Gauss equation",
        sp.expand(gauss).coeff(v,-2)-Q/q*(tau1**2+L**2/4))

F = sp.Matrix([[1,sp.Rational(36,100),sp.Rational(23,100)],
               [0,1,sp.Rational(17,100)], [0,0,1]])
require("Figure 3 positive oriented volume (unit Jacobian)", F.det()-1)
require("Figure 3 marked upper face and cofactor",
        F[:,0].cross(F[:,1])-F.det()*F.inv().T*sp.Matrix([0,0,1]))

R, Theta, Z = sp.symbols("R Theta Z",real=True,positive=True)
def components(rad,angle,height,variable):
    return sp.Matrix([rad.diff(variable),rad*angle.diff(variable),height.diff(variable)])
r=sp.sqrt(R**2+sp.Rational(1,2))
require("Figure 15 F3 axial line, angular and axial tangents",
        components(r,Theta+sp.Rational(65,100)*Z,Z,Z)-sp.Matrix([0,sp.Rational(65,100)*r,1]))
require("Figure 15 F5 radial ray, planar logarithmic spiral",
        components(R,Theta+sp.Rational(96,100)*sp.log(R),Z,R)-sp.Matrix([1,sp.Rational(96,100),0]))
