#!/usr/bin/env python3
"""Exact arithmetic checks AFTER the hand derivations in Phase I.
Python standard library only. Run: python3 check_algebra.py
This is corroboration, not a proof of compatibility or quantifiers.
"""
from fractions import Fraction as Q
from math import factorial
from itertools import permutations
from random import Random

def det(a):
 n=len(a); total=0
 for p in permutations(range(n)):
  inversions=sum(p[i]>p[j] for i in range(n) for j in range(i+1,n))
  term=(-1)**inversions
  for i in range(n): term*=a[i][p[i]]
  total+=term
 return total

def deriv_monomial(i,j,ds,dt,s,t):
 if ds>i or dt>j:return Q(0)
 return Q(factorial(i),factorial(i-ds))*Q(factorial(j),factorial(j-dt))*s**(i-ds)*t**(j-dt)
mons=[(1,0),(0,1),(2,0),(1,1),(0,2),(3,0),(2,1),(1,2),(0,3)]
for s,t in [(Q(3),Q(3)),(Q(7,2),Q(9,2)),(Q(0),Q(-2))]:
 jets=[[deriv_monomial(i,j,a,b,s,t) for i,j in mons] for a,b in mons]
 assert det(jets)==576
print('Nine-monomial jet determinant: 576 at each checked center (hand proof: translation triangular).')

# Formal product/chain-rule expansion: each term f(W jet)*vector.
# Curl of f z contributes curl(z) with f, and u/v cross z with next jet.
terms=[((1,0),'g',1),((0,1),'h',-1),((2,0),'a',1),((1,1),'b',1),((0,2),'d',-1)]
expanded={}
for (i,j),z,sign in terms:
 for jet,item in [((i,j),'curl '+z),((i+1,j),'u x '+z),((i,j+1),'v x '+z)]:
  expanded.setdefault(jet,[]).append(('+' if sign==1 else '-')+item)
for jet in mons: print('W'+('s'*jet[0])+('t'*jet[1])+': '+' '.join(expanded[jet]))

rng=Random(6112026)
for _ in range(200):
 ri=Q(rng.randint(1,9),rng.randint(1,9)); rj=Q(rng.randint(1,9),rng.randint(1,9))
 ui,uj,vi,vj=[Q(rng.randint(-8,8),rng.randint(1,5)) for _ in range(4)]
 ai,aj=ri*ui,rj*uj
 bi,bj=ri*vi-ui/ri,rj*vj-uj/rj
 di,dj=vi/ri,vj/rj
 wedge=lambda x,y,z,w:x*w-y*z
 cr=wedge(ui,uj,ai,aj)-wedge(vi,vj,bi,bj)+wedge(ui,uj,di,dj)
 ci=wedge(vi,vj,ai,aj)+wedge(ui,uj,bi,bj)+wedge(vi,vj,di,dj)
 P=ui*uj-vi*vj; R=ui*vj+vi*uj; delta=rj-ri; k=ri*rj
 assert cr==delta*(P-R/k) and ci==delta*(R+P/k)
print('Spectral pair factor: 200 exact rational samples including repeated-value pairs passed.')
for a,b in [(Q(1),Q(0)),(Q(0),Q(1)),(Q(2,3),Q(-4,5))]:
 assert det([[a,b],[b,-a]])==-(a*a+b*b)
print('Quadratic matrix determinant checked.')

# Physical-frame gradients for representative nonsingular parameter choices.
a,b,r,R,g=Q(2),Q(3),Q(5),Q(7),Q(4)
f1=[[a/r,0,0],[0,b*r,0],[0,g,1/(a*b)]]
f2=[[a*R,0,0],[0,b/R,0],[0,g/R,1/(a*b)]]
A,k,delta,kappa=Q(2),Q(3),Q(1),Q(4)
gamma=(1/A+delta*kappa)/k
f3=[[A*R/r,0,0],[0,k*r/R,delta*r],[0,kappa/R,gamma]]
f5=[[a,0,0],[a*b,a*k,0],[0,0,1/(a*a*k)]]
assert all(det(f)==1 for f in [f1,f2,f3,f5])
for eps in [1,-1]:assert eps*(eps*R*R/(r*r))*(r/R)**2==1
assert 2*Q(1)-2/Q(1)**3==0
print('F1,F2,F3,F5 sample Jacobians and both F4 orientation branches passed; bending critical r=1 confirmed.')
print('Not verified by this script: arbitrary-field compatibility, geometric completeness, critical continuation, global pressures.')
