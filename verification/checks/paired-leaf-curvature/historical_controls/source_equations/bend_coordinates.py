"""Exact source-derived nine-state independent-axis tableau in six directed bends and homothety V.
No gauge condition or universal-force curl is imposed. Original geometry_core retained verbatim.
"""
import sympy as sp
from geometry_core import *
B=sp.symbols('b12 b13 b21 b23 b31 b32')
bij={(0,1):B[0],(0,2):B[1],(1,0):B[2],(1,2):B[3],(2,0):B[4],(2,1):B[5]}
sub={}
for i,j in ((0,1),(0,2),(1,2)):
 k=3-i-j
 eps=sp.LeviCivita(i,j,k)
 sub[a[k]]=eps*(V[j]*bij[i,j]-V[i]*bij[j,i])
 sub[z[k]]=eps*(r[i]*V[j]*bij[i,j]-r[j]*V[i]*bij[j,i])
for i,j in bij:
 assert sp.cancel(K[i,j].subs(sub)-bij[i,j])==0
# e_i bends from source axial parallelisms and original homothety
DB={}
for ii in range(3):
 for (j,k) in bij:
  l=3-j-k; eps=sp.LeviCivita(j,k,l)
  den=eps*(r[j]-r[k])*V[k]
  num=z[l]-r[k]*a[l]
  der=(Dz[ii,l]-r[k]*Da[ii,l])/den-num*DV[ii,k]/(den*V[k])
  DB[ii,j,k]=sp.cancel(der.subs(sub))
DVb=sp.Matrix([[sp.cancel(DV[i,j].subs(sub)) for j in range(3)] for i in range(3)])
vars=(*B,*V)
Fb=[[DB[i,j,k] for (j,k) in bij]+list(DVb.row(i)) for i in range(3)]
def eb(i, expr):
 return sum(sp.diff(expr,vars[h])*Fb[i][h] for h in range(9))
def gam(i,j):
 return bij[i,j] if i!=j else -sum(bij[i,h] for h in range(3) if h!=i)
def edgam(ii,j,k):
 return DB[ii,j,k] if j!=k else -sum(DB[ii,j,h] for h in range(3) if h!=j)
def egauge(i,j,k):
 return sp.cancel(edgam(i,j,k)-edgam(j,i,k)-bij[j,i]*gam(i,k)+bij[i,j]*gam(j,k))
E=[egauge(0,1,0),egauge(0,2,0),egauge(1,2,1)]
m=[sum(V[j]*gam(j,i) for j in range(3)) for i in range(3)]
# Source axis and target axis expressed in 9 independent bend+V vars
aexpr=sp.Matrix([sub[ai] for ai in a]);zexpr=sp.Matrix([sub[zi] for zi in z]);
Yexpr=aexpr.cross(zexpr)

def at(vals):
 return {v:vals[i] for i,v in enumerate(vars)}
