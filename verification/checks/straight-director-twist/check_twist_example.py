"""Section 6.6: straight director lines can have nonzero principal twist."""
import sympy as S

def check():
    x,y,z,k=S.symbols('x y z k', real=True)
    n=S.Matrix([S.cos(k*z), S.sin(k*z),0])
    c=S.Matrix([S.diff(n[2],y)-S.diff(n[1],z),S.diff(n[0],z)-S.diff(n[2],x),S.diff(n[1],x)-S.diff(n[0],y)])
    assert S.simplify(n.dot(c)+k)==0
    acceleration=S.simplify(n[0]*n.diff(x)+n[1]*n.diff(y)+n[2]*n.diff(z))
    assert acceleration==S.zeros(3,1)
    return 'Section 6.6: straight director, twist=-k, PASS'

if __name__=='__main__': print(check())
