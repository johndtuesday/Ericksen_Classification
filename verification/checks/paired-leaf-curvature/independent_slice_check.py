import sympy as S
p,r,q,u,s,v,a,b,c=S.symbols('p r q u s v a b c')
X=u+v;Y=r+s;Z=p+q
L=(p-2*q)*X+3*q*v;M=-3*r*v+3*v*Y-X*Y;N=3*p*r-Z*Y
Vars=(p,r,q,u,s,v,a,b,c)
E=[{p:v*Z,r:-u*Y,q:c+L,u:-u**2+r*s,s:a+M,v:v**2+p*q},
   {p:b+N,r:r**2-u*v,q:-s*Z,u:r*X,s:-s**2+p*q,v:a},
   {p:-p**2-u*v,r:b,q:q**2-r*s,u:c,s:q*Y,v:-p*X}]
def dd(f,which): return S.expand(sum(S.diff(f,xx)*yy for xx,yy in E[which].items()))
E[0][a]=dd(E[0][v],1)+s*E[0][v]+v*a
E[0][b]=dd(E[0][r],2)-u*b-q*E[0][r]
E[0][c]=dd(E[0][u],2)-u*c-q*E[0][u]
E[1][a]=dd(E[1][s],0)-dd(M,1)-s*E[0][s]-v*E[1][s]
E[1][b]=dd(E[1][r],2)+p*E[1][r]+r*b
E[1][c]=dd(E[1][u],2)+p*E[1][u]+r*c
E[2][a]=dd(E[2][v],1)-p*a-r*E[2][v]
E[2][b]=dd(E[2][p],1)-dd(N,2)-p*E[1][p]-r*E[2][p]
E[2][c]=dd(E[2][q],0)-dd(L,2)+u*E[2][q]+q*E[0][q]

def derivative(f,k): return S.expand(sum(S.diff(f,xx)*val for xx,val in E[k].items()))
subs={q:0,p:0,X:0,Y:0} # direct substitution for u=-v, s=-r
subs2={p:0,q:0,s:-r,u:-v}
calC=Z*a+X*b+Y*c+(p-2*q)*Y*X+3*q*s*v
expected=(2*a*c-b*r**2-6*c*r*v,2*a*b+c*v**2)
for index in [0,1]:
 f=S.factor(derivative(calC,index).subs(subs2));assert S.expand(f-expected[index])==0;print(f'E{index+1}C:',f)
for index,x,y in [(0,0,1),(1,1,2),(2,2,0)]:
 ff=derivative(E[y][[a,b,c][index]],x)-derivative(E[x][[a,b,c][index]],y)
 # [E1,E2]=sE1+vE2, [E2,E3]=pE2+rE3, [E3,E1]=uE3+qE1
 if index==0: ff-=s*E[0][a]+v*E[1][a]
 if index==1: ff-=p*E[1][b]+r*E[2][b]
 if index==2: ff-=u*E[2][c]+q*E[0][c]
 # index 2: [E3,E1]c = E3E1c-E1E3c; above x=2,y=0 correct
 expected_res=(-2*(4*a*a-12*a*r*v+11*r*r*v*v),2*(-2*a*r*v-4*b*b+3*r*r*v*v-2*v**4),2*(-2*a*r*v-4*c*c+3*r*r*v*v+2*r**4))
 assert S.expand(ff.subs(subs2)-expected_res[index])==0
 print('Residual',index, S.factor(ff.subs(subs2)))
