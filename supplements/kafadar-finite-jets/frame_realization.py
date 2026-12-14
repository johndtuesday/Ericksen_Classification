"""Construct finite Taylor data for an actual analytic SO(3) frame (benchmark spectra)."""
import sympy as s
from itertools import product,permutations
from collections import Counter
R=s.Rational; I=range(3)
X=s.symbols('X1 X2 X3'); Id=s.eye(3)
def Q(G,i):
    a,b,c=G[:,i]
    return s.Matrix([[0,c,-b],[-c,0,a],[b,-a,0]])

def trpoly(p,n):
    p=s.Poly(s.expand(p),*X)
    return s.Add(*(coef*s.prod(t**k for t,k in zip(X,m)) for m,coef in p.terms() if sum(m)<=n))
def trunc(M,n):return M.applyfunc(lambda p:trpoly(p,n))
def D_cart(M,i):return M.diff(X[i])
def ev(M):return M.subs(dict.fromkeys(X,0))

def construct(G, G1, G2=None):
    """G1[i]=D_i G, G2[i][j]=D_i D_j G. Return a skew polynomial A such that
    (I+A/2)(I-A/2)^(-1) matches the given G jets at X=0."""
    n=3 if G2 is not None else 2
    F1=[Q(G,i) for i in I]
    F2=[[sum((F1[a][b,i]*F1[i] for i in I),s.zeros(3))+F1[a]*F1[b]+Q(G1[a],b) for b in I] for a in I]
    for a,b in product(I,repeat=2):assert F2[a][b]==F2[b][a]
    P=Id+sum((X[a]*F1[a] for a in I),s.zeros(3))+sum((X[a]*X[b]*F2[a][b]/2 for a,b in product(I,repeat=2)),s.zeros(3))
    if G2 is not None:
        Gcart2=[[G2[a][b]+sum((F1[a][b,i]*G1[i] for i in I),s.zeros(3)) for b in I] for a in I]
        for a,b in product(I,repeat=2):assert Gcart2[a][b]==Gcart2[b][a]
        F3={}
        for a,b,c in product(I,repeat=3):
            F3[a,b,c]=sum((F2[a][b][c,i]*F1[i]+F1[a][c,i]*(F1[b]*F1[i]+Q(G1[b],i))+F1[b][c,i]*(F1[a]*F1[i]+Q(G1[a],i)) for i in I),s.zeros(3))+F2[a][b]*F1[c]+F1[a]*Q(G1[b],c)+F1[b]*Q(G1[a],c)+Q(Gcart2[a][b],c)
        for abc,mat in F3.items():assert all(mat==F3[p] for p in permutations(abc))
        P+=sum((X[a]*X[b]*X[c]*M/6 for (a,b,c),M in F3.items()),s.zeros(3))
    P=trunc(P,n); assert trunc(P.T*P-Id,n)==s.zeros(3)
    # Cayley inverse: A=2(P-I)(P+I)^{-1}; expansion in nilpotent P-I.
    N=P-Id
    A=s.zeros(3); power=N
    for j in range(1,n+1):
        A+=(-1)**(j-1)*power/2**(j-1)
        if j<n:power=trunc(power*N,n)
    A=trunc(A,n);assert A+A.T==s.zeros(3)
    # Reconstruct the orthogonal frame from the skew polynomial, via the Taylor expansion
    # of its exact Cayley transform. Independently extract the Gamma field.
    F=Id;power=A
    for j in range(1,n+1):
        F+=power/2**(j-1)
        if j<n:power=trunc(power*A,n)
    F=trunc(F,n);assert F==P
    def directional(M,i,degree):return trunc(sum((F[a,i]*D_cart(M,a) for a in I),s.zeros(*M.shape)),degree)
    columns=[]
    for i in I:
        omega=trunc(F.T*directional(F,i,n-1),n-1)
        columns.append(s.Matrix([omega[1,2],-omega[0,2],omega[0,1]]))
    Gfield=s.Matrix.hstack(*columns);assert ev(Gfield)==G
    GD=[directional(Gfield,i,n-2) for i in I];assert [ev(v) for v in GD]==G1
    if G2 is not None:assert [[ev(directional(GD[j],i,n-3)) for j in I] for i in I]==G2
    return A

