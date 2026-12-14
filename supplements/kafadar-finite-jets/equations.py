"""Exact transcription of Kafadar (1972), pp. 17–20, and independent geometric residuals.

Python indices are zero-based; printed equations are labeled by the one-based
first index a of each cyclic triple (a,b,c). g[a,b] is Gamma_ab in the paper.
d[i][a,b] is partial_i Gamma_ab. The spectrum is c_i, not squared stretches of F.
All tests use exact SymPy rationals or rational functions. No numerical solver.
"""
import sympy as s
from itertools import product
R=s.Rational
cyc=[(0,1,2),(1,2,0),(2,0,1)]
I=range(3)
g=s.Matrix(3,3,s.symbols('g11 g12 g13 g21 g22 g23 g31 g32 g33'))
d=[s.Matrix(3,3,s.symbols('d%d_11 d%d_12 d%d_13 d%d_21 d%d_22 d%d_23 d%d_31 d%d_32 d%d_33'%tuple([i+1]*9))) for i in I]
x=list(g); dx=sum([list(m) for m in d],[])
# direct transcription of Section 2. For each row store (equation, cyclic order)
def printed(c):
 out={}
 for a,b,k in cyc:
  A,B,C=[c[i] for i in (a,b,k)]; u,v,w=g[a,a],g[b,b],g[k,k]
  ab,ac,ba,bc,ka,kb=[g[i,j] for i,j in [(a,b),(a,k),(b,a),(b,k),(k,a),(k,b)]]
  dd=lambda i,j,l:d[i][j,l]
  rr={
  '2.12':dd(b,a,k)-dd(k,a,b)+u*v+u*w-v*w-ab**2-ac**2+bc*kb,
  '2.13':dd(b,b,k)-dd(k,b,b)+v*(ba-ab)+w*(ba+ab)-ac*(bc+kb),
  '2.14':dd(k,a,a)-dd(a,a,k)+u*(ab-ba)+w*(ab+ba)-bc*(ac+ka),
  '2.15':(C-B)*dd(a,a,k)+(B-A)*dd(a,k,a)+(A-B)*dd(b,k,b)+(C-A)*dd(b,b,k)+2*(A-B)*kb*ka+(C-A)*ka*bc+(B-C)*kb*ac+((A-C)*ba+(C-B)*ab)*(u+v),
  '2.16':A*(C-B)*dd(a,a,k)+C*(B-A)*dd(a,k,a)+C*(A-B)*dd(b,k,b)+B*(C-A)*dd(b,b,k)+2*C*(A-B)*kb*ka+B*(C-A)*ka*bc+A*(B-C)*kb*ac+(B*(A-C)*ba+A*(C-B)*ab)*(u+v),
  '2.17':(B-C)*dd(a,a,a)+(A-C)*dd(a,b,b)+(B-A)*dd(a,k,k)+2*((A-C)*bc+(A-B)*kb)*u+2*(A-C)*bc*v+2*(A-B)*kb*w,
  '2.18':(B-A)*dd(a,k,b)+(C-B)*dd(k,a,b)+(B-C)*(1+(B-C)*(1/A+1/C)/4)*u**2+(A-C)**2*(1/A+1/C)/4*v**2+(B-A)*(1+(B-A)*(1/A+1/C)/4)*w**2+(C-B)*ab**2+(A-B)*kb**2+A/C*(B-C)*ab*ba+C/A*(B-A)*bc*kb+(A-C)*(1+(B-C)*(1/A-1/C)/2)*u*v+(C-A)*(1+(A-B)*(1/A-1/C)/2)*v*w+(2*B-A-C+(B-A)*(B-C)*(1/A+1/C)/2)*u*w,
  '2.19':dd(a,k,a)-dd(b,k,b)+dd(b,b,k)+ka*(bc-2*kb)-ba*(u+v),
  '2.20':dd(a,k,a)-dd(b,k,b)-dd(a,a,k)+kb*(ac-2*ka)-ab*(u+v),
  '2.22':(B-A)*dd(a,k,b)+(B-C)*(B+3*C)/(4*C)*u**2+(A-C)*(A+3*C)/(4*C)*v**2+(B-A)**2/(4*C)*w**2+(A-B)*kb**2+A/C*(B-C)*ab*ba+(C-A)*(B-3*C)/(2*C)*u*v+(B-A)*(C-A)/(2*C)*v*w+(B-A)*(B+C)/(2*C)*u*w,
  '2.23':(A-C)*dd(a,b,k)+(C-B)*(C+3*B)/(4*B)*u**2+(A-C)**2/(4*B)*v**2+(A-B)*(A+3*B)/(4*B)*w**2+(A-C)*bc**2+A/B*(C-B)*ac*ka+(C-A)*(C+B)/(2*B)*u*v+(C-A)*(B-A)/(2*B)*v*w+(B-A)*(C-3*B)/(2*B)*u*w,
  '2.28':dd(k,a,a)+dd(k,b,b)-2*(ba-ab)*(u+v)
  }
  for key,value in rr.items():out[(key,a+1)]=s.expand(value)
 return out
# geometric derivation in Kafadar's convention (2.24); Riemann and pressure independent of printed expressions
B={}
for a,b,k in cyc:
 for j in I:
  B[a,b,j]=(g[k,a] if j==a else g[k,b] if j==b else -g[a,a]-g[b,b]); B[b,a,j]=-B[a,b,j]
for a in I:
 for j in I:B[a,a,j]=0

def geom(c):
 out={}
 def diff(p,i):return sum(s.diff(p,gg)*dd for gg,dd in zip(x,d[i]))
 for w,key in [([1,1,1],'g'),(c,'c')]:
  # weights: flatness of c and g. Koszul (constant metric components)
  Q=[s.Matrix(3,3,lambda k,j:(w[k]*B[i,j,k]-w[i]*B[j,k,i]+w[j]*B[k,i,j])/(2*s.sympify(w[k]))) for i in I]
  for i,j,k in cyc:
   M=Q[j].applyfunc(lambda p:diff(p,i))-Q[i].applyfunc(lambda p:diff(p,j))+Q[i]*Q[j]-Q[j]*Q[i]-sum((B[i,j,m]*Q[m] for m in I),s.zeros(3))
   for a,b in product(I,repeat=2):out[(key,i,j,a,b)]=s.expand(M[a,b])
 # pressure as div(c) or div(c^-1) in g. force components div(wP) = sum_i (w_i - w_k) connection^k_ii
 Q=[s.Matrix(3,3,lambda k,j:(B[i,j,k]-B[j,k,i]+B[k,i,j])/2) for i in I]
 for w,key in [(c,'force_c'),([1/v for v in c],'force_inv')]:
  A=[sum((w[i]-w[k])*Q[i][k,i] for i in I) for k in I]
  for i,j,k in cyc:out[(key,i,j)]=s.expand(diff(A[j],i)-diff(A[i],j)-sum(B[i,j,m]*A[m] for m in I))
 return out

def extra4():return [d[0][2,0]-g[2,1]*g[2,0],d[1][2,1]+g[2,0]*g[2,1],d[0][0,2]-g[2,1]*g[0,2],d[1][1,2]+g[2,0]*g[1,2]]
def hyp4():return [d[i][0,0]+d[i][1,1] for i in I]

def printed4(c):
 P=printed(c)
 return [v for (k,a),v in P.items() if k in ['2.13','2.14','2.17','2.19','2.20','2.22','2.23']]+extra4()+hyp4()
