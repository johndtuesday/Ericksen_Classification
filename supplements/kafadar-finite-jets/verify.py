#!/usr/bin/env python3
"""Reproduce the finite-jet witnesses and their non-extension checks.

Run with Python 3 and SymPy (see requirements.txt). No search, randomness,
external data, or numerical tolerance. Each assertion tests exact identities.
"""
import json
from pathlib import Path
from itertools import product
import sympy as s
from equations import g,d,x,dx,cyc,B,I,printed,geom,extra4,hyp4
from frame_realization import construct
R=s.Rational
c=s.symbols('c1 c2 c3',nonzero=True)
benchmark=[R(1,2),R(1),R(2)]
cs=dict(zip(c,benchmark))
idx=list(product(I,repeat=2))
Z=[[s.Matrix(3,3,s.symbols('z%d%d_0:9'%(i+1,j+1))) for j in I] for i in I]
W=[[[s.Matrix(3,3,s.symbols('w%d%d%d_0:9'%(i+1,j+1,k+1))) for k in I] for j in I] for i in I]
zlist=sum([list(Z[i][j]) for i,j in idx],[])

def D(p,i):
    """Formal left directional derivative D_i. Never commute slots silently."""
    rhs=list(d[i])+sum([list(Z[i][j]) for j in I],[])+sum([list(W[i][j][k]) for j,k in idx],[])
    return s.expand(sum(s.diff(p,a)*b for a,b in zip(x+dx+zlist,rhs) if a in p.free_symbols))

def comm(i,j,a,b):
    """Equation (2.24) applied to the scalar Gamma_ab."""
    return Z[i][j][a,b]-Z[j][i][a,b]-sum(B[i,j,m]*d[m][a,b] for m in I)

def data(G,G1,G2=None):
    subs=dict(zip(x,list(G)))|dict(zip(dx,sum([list(M) for M in G1],[])))
    if G2 is not None:subs.update(dict(zip(zlist,sum([list(G2[i][j]) for i,j in idx],[]))))
    return subs

def exact(p):return s.cancel(p)

def check(label,rows,sub):
    if not isinstance(rows,dict):rows=dict(enumerate(rows))
    failures={k:exact(s.sympify(v).xreplace(sub)) for k,v in rows.items() if exact(s.sympify(v).xreplace(sub))!=0}
    if failures:raise AssertionError((label,failures))
    print(f'PASS {label}: {len(rows)} exact zero residuals')

def L2(c):
    a,b,h=c; A=a*(b-h)/(h*(a-b)); B=b*(a-h)/(h*(a-b))
    G=s.Matrix([[0,1,0],[1,0,0],[0,0,0]])
    U=[s.zeros(3) for i in I]; U[0][2,1]=A; U[1][2,0]=B; U[2][0,1]=-1; U[2][1,0]=1
    V=[[s.zeros(3) for j in I] for i in I]
    for i,value in [(0,2*A),(1,-2*B),(2,2)]: V[i][i][0,1]=V[i][i][1,0]=value
    V[0][2][2,1]=-A;V[1][2][2,0]=B
    return G,U,V,A,B

def reduced(c):
    """(4.3) and (4.4), exactly as printed, cyclic triples."""
    out={}
    for a,b,k in cyc:
        out[a+1,1]=d[a][b,k]+g[b,k]**2+c[a]*(c[b]-c[k])/(c[b]*(c[k]-c[a]))*g[k,a]*g[a,k]
        out[a+1,2]=d[b][b,k]-g[a,k]*(g[b,k]+g[k,b])
        out[a+1,3]=d[a][k,b]-g[k,b]**2-c[a]*(c[b]-c[k])/(c[k]*(c[a]-c[b]))*g[a,b]*g[b,a]
        out[a+1,4]=d[k][k,b]+g[a,b]*(g[b,k]+g[k,b])
        out[a+1,5]=d[a][k,a]-d[b][k,b]+g[a,k]*(g[b,k]+g[k,b])+g[k,a]*(g[b,k]-2*g[k,b])
        out[a+1,6]=(g[a,b]+g[b,a])*d[b][k,b]+(g[b,k]+g[k,b])*d[k][a,k]+(g[k,a]+g[a,k])*d[a][b,a]-3*g[b,a]*g[k,b]*g[a,k]
    return out

def L4(c):
    a,b,h=c
    G=s.diag(1,-1,0)
    U=[s.zeros(3) for i in I]
    U[0][1,2]=-(a-b)*(a+3*b)/(4*b*(a-h))
    U[0][2,1]=((a+b)**2-4*a*h)/(4*h*(a-b))
    U[1][0,2]=-(a-b)*(3*a+b)/(4*a*(b-h))
    U[1][2,0]=((a+b)**2-4*b*h)/(4*h*(a-b))
    U[2][0,1]=-(3*a*a+2*a*b-4*a*h-b*b)/(4*a*(b-h))
    U[2][1,0]=-(a*a-2*a*b-3*b*b+4*b*h)/(4*b*(a-h))
    return G,U

def L3zero(c):
    a,b,h=c; t=(b-h)/(a-b); u=(h-a)/(a-b)
    G=s.Matrix([[1,0,1],[0,1,1],[t,u,-1]])
    U=[s.Matrix([[-2,0,u],[0,-2,t],[2*u*t,-u*(4+t),2]]),
       s.Matrix([[2,0,-u],[0,2,-t],[t*(3-t),0,-2]]),s.zeros(3)]
    return G,U

def L3nonzero(c):
    a,b,h=c; t=(b-h)/(a-b); u=(h-a)/(a-b); A=a*t/h
    v=u-2*A; delta=2*A+2*t*v
    p1=v**2+(a*b+2*a*h-3*h**2)/(h*(a-b))
    p2=t**2+(a*a*b-a*b*b+2*a*b*h-3*a*h*h-4*b*b*h+7*b*h*h-2*h**3)/(h*(a-b)**2)
    G=s.Matrix([[1,1,1],[1,1,1],[t,v,-1]])
    U=[s.Matrix([[-2,2*v,u-2],[2*v,-2,t],[(1+delta)/2,p1,2]]),
       s.Matrix([[2,-2*t,-u*(1+2*b/h)],[-2*t,2,v+3],[p2,(1-delta)/2,-2]]),
       s.Matrix([[0,1,-1],[1,0,1],[-u,(1+2*a/h)*t,0]])]
    return G,U

def L3_conditions(zero):
    out=[g[1,1]+g[2,2],g[2,2]+g[0,0],g[0,1]-g[1,0]]
    out += [D(v,i) for v in out.copy() for i in I]
    out += [d[2][2,2],d[0][0,1]-2*g[2,1]*g[0,1],d[1][0,1]+2*g[2,0]*g[0,1]]
    if zero:out += [g[0,1]]+[d[i][0,1] for i in I]
    else:out += [g[0,1]*(d[0][2,0]+d[1][2,1])+g[2,2]*d[2][0,1]]
    return out

def serialize(M):return [[str(s.factor(M[i,j])) for j in range(M.cols)] for i in range(M.rows)]

def main():
    print('Kafadar finite-jet audit | SymPy',s.__version__)
    print('All-spectrum identities: c_i are distinct and positive; scale-invariant, so det c=1 may be imposed.')
    P=printed(c);Q=geom(c)
    print('\nLEMMA 2')
    G,U,V,A,Bb=L2(c); sub=data(G,U,V)
    H=reduced(c)
    check('L2 (4.3) and all cyclic (4.4)',H,sub)
    check('L2 D_i of (4.3),(4.4)',[D(v,i) for v in H.values() for i in I],sub)
    check('L2 full printed Section 2, all spectra',P,sub)
    check('L2 full printed Section 2 first prolongation', [D(v,i) for v in P.values() for i in I],sub)
    check('L2 independently constructed curvature and pressure residuals',Q,sub)
    check('L2 geometric first prolongation',[D(v,i) for v in Q.values() for i in I],sub)
    check('L2 all scalar commutators (2.24)',[comm(i,j,a,b) for i,j,_ in cyc for a,b in idx],sub)
    check('L2 zero diagonals through order two',[g[i,i] for i in I]+[d[j][i,i] for i,j in idx]+[Z[j][k][i,i] for i,j,k in product(I,repeat=3)],sub)
    assert sum(any(v!=0 for v in G.row(i)) for i in I)==2
    # Missing second prolongation of named equations: ordered triple derivative slots cancel.
    e=H[1,3]; h=H[1,6]
    obstruction=D(D(e,1),1)-D(D(h,0),1)/2+D(comm(0,1,2,1),1)
    val=exact(obstruction.xreplace(sub))
    assert exact(val-2*A*Bb)==0
    print('PASS L2 missing compatibility = 2*A*B (all spectra, nonzero); benchmark',val.subs(cs))
    print('\nLEMMA 4')
    G4,U4=L4(c);sub4=data(G4,U4)
    check('L4 full printed Section 2, all spectra',P,sub4)
    check('L4 independent curvature and pressure residuals',Q,sub4)
    check('L4 hypothesis through first order',[g[0,0]+g[1,1]]+hyp4(),sub4)
    check('L4 four displayed additional equations',extra4(),sub4)
    assert (G4[1,1]+G4[2,2],G4[2,2]+G4[0,0])==(-1,1)
    # R=0 follows by algebraic combination of Section 2 and D2(hypothesis).
    r=d[2][2,1]+g[2,0]*(g[0,0]+g[2,2])+g[0,1]*(g[1,2]+g[2,1])
    comb=(P['2.13',3]+P['2.14',3]-P['2.19',3]+P['2.20',3])/2-P['2.17',2]/(2*(c[1]-c[0]))
    hyp={g[1,1]:-g[0,0],d[1][1,1]:-d[1][0,0]}
    assert exact((comb+r).xreplace(hyp))==0
    val4=exact((D(r,1)-D(extra4()[1],2)-comm(1,2,2,1)).xreplace(sub4))
    target=(c[0]+c[1])*(c[0]+c[1]-2*c[2])/(2*c[2]*(c[0]-c[1]))
    assert exact(val4-target)==0
    print('PASS L4 missing compatibility =',s.factor(val4),'; benchmark',val4.subs(cs))
    print('\nLEMMA 3 (supplementary, finite-level only)')
    G30,U30=L3zero(c);sub30=data(G30,U30)
    check('L3 zero branch, full printed Section 2, all spectra',P,sub30)
    check('L3 zero branch, independent geometry, all spectra',Q,sub30)
    check('L3 zero branch, displayed conditions and differentiated hypotheses',L3_conditions(True),sub30)
    G31,U31=L3nonzero(c);sub31=data(G31,U31)
    check('L3 nonzero branch, full printed Section 2, all spectra',P,sub31)
    check('L3 nonzero branch, independent geometry, all spectra',Q,sub31)
    check('L3 nonzero branch, displayed conditions and differentiated hypotheses',L3_conditions(False),sub31)
    assert G31[0,1]!=0 and G31[2,2]!=0 and G30[2,2]!=0
    # In the benchmark, the finite algebraic compatibility polynomial of two curvature rows.
    PP=printed(benchmark)
    h3=11*g[0,0]**2+3*g[0,1]**2-g[0,2]*g[2,0]+3*g[1,2]*g[2,1]
    combo=d[2][0,1]-d[2][1,0]-R(2,3)*PP['2.22',3]-PP['2.23',3]
    assert exact((combo+2*h3/3).xreplace({g[1,1]:g[0,0],g[2,2]:-g[0,0],g[1,0]:g[0,1]}))==0
    for sub3,name in [({k:s.sympify(v).subs(cs) for k,v in sub30.items()},'zero'),({k:s.sympify(v).subs(cs) for k,v in sub31.items()},'nonzero')]:
        assert exact(h3.xreplace(sub3))==0
        val=exact(D(h3,0).xreplace(sub3));assert val!=0
        print('PASS L3',name,'branch missing D1 polynomial residual =',val)
    print('\nCARTESIAN REALIZATION AT BENCHMARK')
    # Reconstruct all four witnesses as exact finite Taylor data of analytic SO(3) frames.
    results={}
    def rec(name,items):
        G=items[0].subs(cs); U=[m.subs(cs) for m in items[1]]
        V=[[m.subs(cs) for m in row] for row in items[2]] if len(items)==3 else None
        skew=construct(G,U,V)
        print('PASS',name,'Cayley SO(3) realization, degree',3 if V else 2)
        results[name]={'Gamma':serialize(G),'D_Gamma':[serialize(m) for m in U],
                       'DD_Gamma':[[serialize(m) for m in row] for row in V] if V else None,
                       'Cayley_skew_A':serialize(skew)}
    rec('Lemma_2',(G,U,V));rec('Lemma_4',(G4,U4));rec('Lemma_3_zero',(G30,U30));rec('Lemma_3_nonzero',(G31,U31))
    Path(__file__).with_name('witnesses.json').write_text(json.dumps({'spectrum':['1/2','1','2'],'indices':'D_Gamma[i][a][b] = partial_(i+1) Gamma_(a+1,b+1); DD_Gamma[i][j] has outer i then inner j.','witnesses':results},indent=2)+'\n')
    print('\nALL CHECKS PASSED. Finite algebraic implications, not counterexamples to the neighborhood theorems.')

if __name__=='__main__':main()
