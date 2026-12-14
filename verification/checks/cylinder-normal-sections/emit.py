"""Build the ambient polynomial residuals before taking a section or a local Taylor expansion."""
import flint
import attachment
from circuit import Circuit, RAW, col, rhs, multiply
import sympy as sp

def rows(s,u,prime):
    if prime:
        attachment.P=prime
        return attachment.system(s,u)[0]
    h,U=sp.symbols('h u')
    def coeff(c):
        v=sp.cancel(sp.sympify(c).subs({h:sp.Rational(s-1,u-1),U:u}))
        return flint.fmpq(int(v.p),int(v.q))
    m=Circuit(coeff)
    ctx=flint.fmpq_mpoly_ctx.get(['z'+str(i) for i in range(17)])
    z=ctx.gens(); zero=ctx.constant(0)
    b=m.evaluate(RAW,z); Y,E=col(b['Y']),col(b['E'])
    B=rhs(Y,E,b['J'],b['N'],b['C']);T=multiply(b['T'],B)
    F=[[d.get(i*n+j,zero) for d,n in ((Y,9),(E,6),(T,2)) for j in range(n)] for i in range(3)]
    def der(v,i):return sum((v.derivative(j)*F[i][j] for j in range(17)),zero)
    seed=list(col(b['low']).values())+list(multiply(b['L'],B).values())
    comm=[der(F[j][t],i)-der(F[i][t],j)-sum((z[n+k]*F[k][t] for k in range(3)),zero)
          for i,j,n in ((0,1,0),(0,2,3),(1,2,6)) for t in (15,16)]
    return seed+comm+[der(g,i) for g in seed for i in range(3)]

