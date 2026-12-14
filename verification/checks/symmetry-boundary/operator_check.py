"""Cross-check raw circuit evaluations with the independently expanded model over Q."""
import json
from fractions import Fraction as Q
from pathlib import Path
from functools import lru_cache
import sympy as sp
from circuit import Circuit, RAW, col, multiply, rhs

root=Path(__file__).resolve().parent
h,u=sp.symbols("h u")
def coeff(s):
    t=sp.cancel(sp.sympify(s).subs({h:-sp.Rational(1,4),u:4}))
    return Q(int(t.p),int(t.q))
def expanded(poly,state):
    @lru_cache(None)
    def monomial(m):
        result=Q(1)
        for x,j in zip(state,m):
            if j:result*=x**j
        return result
    return sum((Q(n,d)*monomial(tuple(m)) for m,n,d in poly),Q(0))
def check():
    model=Circuit(coeff);other=json.loads((root/'independent_benchmark.json').read_text())
    for seed in (1,2):
        state=[Q(((j*5+seed*3)%11)-4,1+j%3) for j in range(17)]
        V=model.evaluate(RAW,state)
        y,e=col(V['Y']),col(V['E'])
        H=rhs(y,e,V['J'],V['N'],V['C']); t=multiply(V['T'],H)
        for i,field in enumerate(other['fields']):
            actual=[row.get(n*i+j,0) for row,n in ((y,9),(e,6),(t,2)) for j in range(n)]
            assert actual==[expanded(p,state) for p in field]
    print("Two exact rational states, all 102 evolution entries agree.")
if __name__=='__main__':check()
