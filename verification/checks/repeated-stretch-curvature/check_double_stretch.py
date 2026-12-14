"""Two-jet test in Cartesian coordinates and angular commutator for Appendix C."""
from functools import lru_cache
import sympy as s

t = s.symbols("t", positive=True)
n = (0, 0, 1)
idx = range(3)
u = [[s.Symbol(f"d{a}{i}") if a<2 else 0 for i in idx] for a in idx]
def u2(a,i,j):
    if a==2:
        return -sum(u[b][i]*u[b][j] for b in range(2))
    return s.Symbol(f"e{a}{min(i,j)}{max(i,j)}")

inv = (1,1,t**-2)
def g1(i,a,b):
    return (t*t-1)*(u[a][i]*n[b]+n[a]*u[b][i])
def g2(i,j,a,b):
    return (t*t-1)*(u2(a,i,j)*n[b]+u[a][i]*u[b][j]+u[a][j]*u[b][i]+n[a]*u2(b,i,j))
def L(a,i,j):
    return (g1(i,j,a)+g1(j,i,a)-g1(a,i,j))/2
@lru_cache(None)
def G(a,i,j):
    return inv[a]*L(a,i,j)
def dG(k,a,i,j):
    return -sum(inv[a]*g1(k,a,b)*inv[b]*L(b,i,j) for b in idx)+inv[a]*(g2(k,i,j,a)+g2(k,j,i,a)-g2(k,a,i,j))/2
def R(a,b,i,j):
    return dG(i,a,j,b)-dG(j,a,i,b)+sum(G(a,i,k)*G(k,j,b)-G(a,j,k)*G(k,i,b) for k in idx)

def check(name, expr):
    assert s.factor(expr)==0, (name,s.factor(expr))
    print(name,"PASS")

w=(u[1][0]-u[0][1])/2
curl = (-u[1][2],u[0][2],2*w)
for i in range(2):
    dw=(sum(u[a][i]*curl[a] for a in idx)+u2(1,0,i)-u2(0,1,i))/2
    check(f"horizontal curvature {i}", R(i,2,0,1)/t-(t-1/t)*(-dw+2*w*u[i][2]))
S=s.Matrix([[u[a][i] for i in range(2)] for a in range(2)])
S=(S+S.T)/2
normal_dtheta=sum(u2(a,a,2) for a in idx)
check("normal Ricci comparison",sum(R(a,2,a,2) for a in range(2))/t**2
      -(1-1/t**2)*(normal_dtheta+s.trace(S*S)+2*t**2*w**2))

K,B,Z=s.symbols("K B Z",real=True)
coords=(K,B,Z)
vx=(Z,-1-B**2,3*K-3*K*B**2-5*B*Z)
mx=(-K**2,-2*K*B-Z,-3*K*Z-B*K**2)
def act(row,f):
    return sum(c*s.diff(f,x) for c,x in zip(row,coords))
def debt(f):
    return act(vx,act(mx,f))-act(mx,act(vx,f))-K*act(vx,f)+B*act(mx,f)
check("bracket on angular curvature K",debt(K))
check("bracket on angular curvature B",debt(B))
check("bracket on its remaining derivative Z",debt(Z)+8*((Z+K*B)**2+K**2))
