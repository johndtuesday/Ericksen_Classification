"""Appendix E.1.2: Hessian of screw orbit speed on the quotient."""
import sympy as S

def check():
    r,omega,tau=S.symbols('r omega tau',positive=True,real=True)
    b=S.sqrt(omega**2*r**2+tau**2)
    gphi=tau**2*r**2/b**2
    factor=(2*omega*tau)**2/(4*b**3)
    assert S.simplify(S.diff(b,r,2)-factor)==0
    # Covariant second phi-phi derivative of a radial scalar, divided by g_phi phi:
    hphi=S.diff(gphi,r)*S.diff(b,r)/(2*gphi)
    assert S.simplify(hphi-factor)==0
    return 'Appendix E.1.2: Hess quotient = C_Y^2*g/(4|Y|^3), PASS'

if __name__=='__main__': print(check())
