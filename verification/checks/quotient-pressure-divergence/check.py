"""Compare coordinate divergence to the quotient formula on exact non-diagonal jets."""
import sympy as s

t,x,y=s.symbols("t x y")
coords=(t,x,y)
def metric(U,eta,K):
    row=s.Matrix.vstack(s.ones(1),eta)
    return U*row*row.T+s.diag(0,K)

def test(swap):
    K=s.Matrix([[2+x+y,x-2*y],[x-2*y,3-x+y]])
    N=s.Matrix([[4+x+2*y,1+2*x-y],[1+2*x-y,3+y]])
    U,V=2+x,4-y
    eg=s.Matrix([1+x+y,2*x-y]);ec=s.Matrix([2-x+y,1+x+2*y])
    if swap: K,N,U,V,eg,ec=N,K,V,U,ec,eg
    # Fix the trace of the endomorphism by a scalar conformal change of h.
    b=ec-eg
    Kinv=K.inv()
    factor=7/((Kinv*N).trace()+V/U+V*(b.T*Kinv*b)[0])
    N,V=factor*N,factor*V
    g=metric(U,eg,K); h=metric(V,ec,N); mu=s.sqrt(g.det())
    # Only first jets at the base point are needed.
    at=lambda z:z.subs({x:0,y:0})
    G,H=at(g),at(h); C=G.inv()*H
    j=V*Kinv*b; A=Kinv*N; T=A.trace()
    deriv=lambda j,z:at(z.diff(coords[j]))
    dC=lambda j:G.inv()*(deriv(j,h)-deriv(j,g)*C)
    divj=sum(deriv(a+1,mu*j[a])/at(mu) for a in range(2))
    for k in range(3):
        raw=sum(dC(a+1)[a+1,k]+deriv(a+1,mu)*C[a+1,k]/at(mu) for a in range(2))-(G.inv()*deriv(k,g)*C).trace()/2
        predicted=divj
        if k:
            m=k-1
            da=sum(deriv(a+1,mu*A[a,m])/at(mu) for a in range(2))
            stress=(at(Kinv*N*Kinv)*deriv(k,K)).trace()
            curl=sum(at(j[a])*(deriv(a+1,ec[m])-deriv(k,ec[a])) for a in range(2))
            predicted=divj*at(ec[m])+da-stress/2-deriv(k,T)/2-(7-at(T))*deriv(k,V)/(2*at(V))+curl
        assert s.simplify(raw-predicted)==0
for swap in [False,True]:test(swap)
print("Both exact non-diagonal first-jet controls agree in all three components.")
