"""Characteristic-zero certificates for all seven direction supports."""
from itertools import combinations
import sympy as s
from circuit import RAW, Circuit, col, multiply, rhs

h, u = s.symbols("h u")
v = s.symbols("a b c")
a, b, c = v
# Each entry lists derivative slots, bracket rows and the associated determinant.
Q_PIVOTS = {
    (0,1,2): (range(6), (0,1,3,5,7,8), 2*h*a**2*b**2*c**2),
    (1,2): (range(6), (0,1,2,4,5,7), 2*h*b**3*c**3),
    (0,2): (range(6), (0,1,2,3,4,8), -2*h*(h-1)*a**3*c**3),
    (0,1): (range(6), (0,1,2,3,4,7), -2*h**2*a**3*b**3),
    (0,): ((0,1,2,3,4), (0,2,3,7,8), h**2*a**5),
    (1,): ((0,1,2,4,5), (1,2,3,5,7), -h**2*b**5/(h-1)),
    (2,): ((1,2,3,4,5), (0,1,4,5,8), -(h-1)*c**5),
}

def extract(block, width, offset, nslots):
    result = s.zeros(width, nslots)
    for i, _, terms in RAW[block][2]:
        for m, coeff in terms:
            if len(m)==1 and offset <= m[0] < offset+nslots:
                result[i%width,m[0]-offset] += v[i//width] * s.sympify(coeff)
    return result


def check():
    M, T = extract("Y",9,9,6), extract("E",6,15,2)
    for supp,(slots,rows,det) in Q_PIVOTS.items():
        N=M.subs({v[i]:0 for i in range(3) if i not in supp})
        assert s.factor(N.extract(rows,slots).det(method="domain-ge")-det)==0
        if len(supp)==1:
            k=next(iter(set(range(6))-set(slots))); assert N[:,k] == s.zeros(9,1)
        print("q",supp,s.factor(det))
    for rows,det in [((0,4),c*c),((2,3),h*b*b/2),((1,5),h*a*a/2)]:
        assert s.factor(T.extract(rows,(0,1)).det()-det)==0
    print("t rank two on every nonzero complex generator.")
    model=Circuit(s.sympify)
    for j,label in ((5,44),(3,37),(0,33)):
        state=[0]*17;state[9+j]=1
        data=model.evaluate(RAW,state)
        H=rhs(col(data['Y']),col(data['E']),data['J'],data['N'],data['C'])
        fourth={i:s.factor(x) for i,x in multiply(data['L'],H).items() if s.factor(x)!=0}
        assert fourth=={label:8}
        print("coefficient of q_%d squared in B_%d = 8"%(j,label))
    d=s.symbols('D0:3')
    squares=[d[1]-d[2],d[2]-d[0],d[0]-d[1]]
    assert s.expand(sum(squares))==0 and s.expand(sum(t*w for t,w in zip(d,squares)))==0
    assert s.simplify(1/(s.Rational(1,4))-5+4/s.Rational(4))==0

if __name__=="__main__":
    check()
