"""Check every non-unit denominator in the progression proof over its residue field."""
from pathlib import Path
import json,flint,sympy as sy
import attachment
A=sy.Symbol('a')
def polynomials():
    cert=json.loads(Path('pgcert.json').read_text())
    squares=json.loads(Path('pgsquare.json').read_text())
    den=[z for c in cert for z in [*(w[3] for w in c['weights']),*(v[1] for v in c['quartic'])]]
    den.extend(w[-1] for i,ws in squares for w in ws)
    den+=json.loads(Path('pg4_lin.json').read_text())
    out=set()
    for t in set(den):
        for f,n in sy.factor_list(sy.sympify(t.replace('^','**')))[1]:
            g=sy.Poly(f,A).clear_denoms(convert=True)[1].primitive()[1]
            out.add(g.as_expr())
    return sorted(out-{A,A-1,A+1,A*A+1},key=str)
def check(f):
    F=sy.Poly(f,A)
    for prime in sy.primerange(101,5000):
        p=int(prime)
        if int(F.LC())%p==0:continue
        g=flint.nmod_poly([int(v)%p for v in reversed(F.all_coeffs())],p)
        for fac,e in g.factor()[1]:
            if fac.degree()!=1 or e!=1:continue
            a=-int(fac[0])*pow(int(fac[1]),-1,p)%p
            if not a:continue
            s=pow(a,-4,p);u=-pow(a,-2,p)%p
            if len({0,1,s,u})!=4:continue
            attachment.P=p
            counts,tail=attachment.test(s,u,a,4,more=True,check_dense=True)
            if (counts+tail)[-1]==0:
                print('PASS',f,'p,a,s,u',p,a,s,u,'counts',counts+tail,flush=True);return
    raise ValueError(f)
if __name__=='__main__':
    fs=polynomials();print(len(fs),fs,flush=True)
    for f in fs:check(f)
