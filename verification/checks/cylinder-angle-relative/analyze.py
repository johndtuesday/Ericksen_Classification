"""Polynomial normalization for the angle b=a²."""
import sympy as S
s,u,a,b=S.symbols('s u a b')
def par(t):return S.sympify(t.replace('^','**'))
def bform(f):
 p=S.Poly(f,a); assert all(i[0]%2==0 for i,v in p.terms())
 return sum(c*b**(i[0]//2) for i,c in p.terms())
def canon(f):
 return S.Poly(f,s,u,b).monic().as_expr()
