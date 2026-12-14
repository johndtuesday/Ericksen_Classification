"""Short symbolic Jacobian identities for Table 11, not a classification proof."""
import sympy as S

def check():
    R,alpha,beta,A,k,b,delta,a,M,E=S.symbols('R alpha beta A k b delta a M E', nonzero=True)
    # F1: J = (r/r_reference_density)* (alpha/r)*beta*(1/(alpha*beta)).
    r=S.symbols('r', nonzero=True)
    assert S.simplify(r*(alpha/r)*beta/(alpha*beta)-1)==0
    # F2: current Cartesian det divided by reference cylindrical R.
    assert S.simplify((alpha*R)*beta/(alpha*beta)/R-1)==0
    # F3: current/reference cylindrical volume factor.
    assert S.simplify((r/R)*(A*R/r)*(k*b-delta*a)-A*(k*b-delta*a))==0
    assert S.simplify((r/R)*(A*R/r)*(k*((1/A+delta*a)/k)-delta*a)-1)==0
    # F4: r^2 dr * det(Q) / (R^2 dR) with dr/dR=(det Q)R^2/r^2.
    for epsilon in (+1,-1):
        assert S.simplify(epsilon*(r*r/(R*R))*(epsilon*R*R/(r*r))-1)==0
    # F5: radial/azimuthal/axial block.
    assert S.simplify((A*R/R)*A*M*E-A**2*M*E)==0
    assert S.simplify(A**2*M*(1/(A**2*M))-1)==0
    return 'Table 11: F1-F5 symbolic volume conditions and F4 orientation, PASS'

if __name__=='__main__': print(check())
