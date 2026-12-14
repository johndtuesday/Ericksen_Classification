"""Independent identity check of manuscript S3/S5; no classification certificate."""
import sympy as s
a,b,c,d,e,f,t=s.symbols('a b c d e f lambda')
j=1-t;k=t/j
v=(a,b,c,d,e,f)
U1=(k*e*f,-t*c*d,-e*d+e*f/j,b*c,j*c*d-c*f,a*e)
U2=(-b*f-k*e*f,a*d,-e*f/j,-a*b/t,c*f,-a*(b+k*e)/k)
D=lambda U,expr:s.expand(sum(q*s.diff(expr,x) for x,q in zip(v,U)))
assert all(s.cancel(D(U1,y)-D(U2,x))==0 for x,y in zip(U1,U2))
for expr in (j*c*c+e*e,b*b+t*d*d,a*a-k*f*f):
 assert s.cancel(D(U1,expr))==s.cancel(D(U2,expr))==0
print('PASS: [U1,U2]=0 and all three invariants preserved by both fields.')
