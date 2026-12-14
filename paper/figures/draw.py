"""Render the illustrations as vector PDFs. Coordinates are for a printed diagram unless a formula supplies a curve."""
from pathlib import Path
import numpy as np
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.patches import FancyBboxPatch,Polygon,Ellipse,Arc
from matplotlib import rcParams
rcParams.update({'font.family':'DejaVu Sans','mathtext.fontset':'stix','font.size':10.2,'pdf.fonttype':42,'axes.linewidth':0})
out=Path(__file__).resolve().parent
T='#176671';O='#a2502e';I='#223645';G='#56717a';L='#eaf3f2';PE='#f8efe8'
def art(h):
 global f,a
 f=plt.figure(figsize=(7.1,h*.49));a=f.add_axes([.018,.025,.964,.95]);a.set(xlim=(0,14),ylim=(0,h));a.axis('off')
def tx(x,y,s,sz=10,c=I,ha='center',bold=False,va='center'):
 return a.text(x,y,s,ha=ha,va=va,fontsize=sz,color=c,weight='bold' if bold else 'normal',linespacing=1.22)
def line(x,y,c=I,lw=1.2,ls='-'):a.plot(x,y,c=c,lw=lw,ls=ls,solid_capstyle='round')
def arr(x1,y1,x2,y2,c=I):
 a.annotate('',(x2,y2),(x1,y1),arrowprops=dict(arrowstyle='-|>',color=c,lw=1.1,shrinkA=0,shrinkB=0,mutation_scale=9))
def box(x,y,w,h,s,sz=10,c=T,fill=L):
 a.add_patch(FancyBboxPatch((x-w/2,y-h/2),w,h,boxstyle='round,pad=0.025,rounding_size=0.09',facecolor=fill,edgecolor=c,lw=.85));tx(x,y,s,sz)
def pt(x,y,c=I):a.plot([x],[y],'.',color=c,ms=6)
def done(k):
 if __import__('os').environ.get('PAPER_ONLY_FIG') and k!=__import__('os').environ.get('PAPER_ONLY_FIG'):
  plt.close(f);return
 if k not in {'cell','commutator','foliations','leafshear'} and __import__('os').environ.get('PAPER_SELECTED_ART'):
  plt.close(f);return
 f.savefig(out/(k+'.pdf'),metadata={'Title':k,'Creator':'Editable mathematical illustrations'});plt.close(f)
def poly(xys,c=T,fill=L):
 a.add_patch(Polygon(xys,closed=True,fc=fill,ec=c,lw=1))
art(3.9)
def cell(x,y,shear,dep):
 u=np.array([1.60,.08]) if x<4 else np.array([2.80,.08]);v=np.array([shear,.45]);w=np.array([.12,dep]) if x<4 else np.array([1.05,dep]);o=np.array([x,y])
 poly([o,o+u,o+u+v,o+v],T if x<4 else O,L if x<4 else PE)
 for p,q in [(o,o+w),(o+u,o+u+w),(o+v,o+v+w),(o+u+v,o+u+v+w),(o+w,o+u+w),(o+w,o+v+w),(o+u+w,o+u+v+w),(o+v+w,o+u+v+w)]:line([p[0],q[0]],[p[1],q[1]],G,.85)
 arr(*o,*(o+u),T if x<4 else O)
 tx(x+1.25,.36,'Material element' if x<4 else 'Current element',11,bold=True)
 return o+.5*u+.5*v
p=cell(1.15,1.25,.48,1.20);q=cell(8.82,1.25,.62,.65)
arr(5.18,1.96,8.02,1.96);tx(6.60,2.32,r'edge: $\mathbf{F}\,d\mathbf{X}$',11)
tx(2.6,3.52,r'oriented face $\mathbf{N}\,dA$',10);line([2.6,2.6,p[0]],[3.28,2.92,p[1]],O,.8)
tx(10.90,3.52,r'image face $(\mathrm{cof}\,\mathbf{F})\mathbf{N}\,dA$',10);line([10.87,10.87,q[0]],[3.28,2.92,q[1]],O,.8)
tx(6.65,.91,r'volume: $dv=J\,dV$',10)
done('cell')
art(3.2)
for off,rev in [(0,False),(7,True)]:
 tx(off+3.5,2.92,r'$\mathbf{b}_2$ then $\mathbf{b}_1$' if rev else r'$\mathbf{b}_1$ then $\mathbf{b}_2$',10,bold=True)
 o=np.array([off+1.0,.43]);u=np.array([2.0,0]);v=np.array([.85,.74]);w=np.array([0,.78])
 for i,j in [(o,o+u),(o,o+v),(o+u,o+u+v),(o+v,o+u+v)]:line([i[0],j[0]],[i[1],j[1]],'#b4c5c7',.9)
 p=o+(v if rev else u);q=o+u+v+(0 if rev else w);arr(*o,*p,T);arr(*p,*q,T);pt(*q,O)
 tx(off+3.68,2.30,r'$(a,b,0)$' if rev else r'$(a,b,ab)$',11)
 if not rev:
  line([q[0],q[0]],[q[1]-.78,q[1]],O,.8,'--'); tx(q[0]+.22,q[1]-.38,'$ab$',9,O,ha='left')
done('commutator')
art(4.26)
def plane(x,y,twist,idx):
 # Each row depicts a different field in its own small neighborhood.
 for j in [-1,0,1]:
  tilt=(j*.23 if twist else 0);cx=x+.41*j;cy=y+.06*j
  u=np.array([.25,.10+tilt]);v=np.array([.11,.16]);o=np.array([cx,cy]);poly([o-u-v,o+u-v,o+u+v,o-u+v],O if twist else T,PE if twist else L)
for i,nt in enumerate([2,1,0,3]):
 x=1.72+3.50*i;tx(x,3.95,'Subcase 2.'+str(i+1),11,bold=True)
 for j in range(3):plane(x,2.92-.65*j,j>=3-nt,j)
 tx(x,.77,f'{nt} twisting\n{3-nt} integrable',10.5)
tx(7,.17,'Parallel marks: integrable example     •     Turning marks: twisting example',9.3,G)
done('foliations')
art(3.25)
arr(1,.67,12.98,.67,T);tx(8.35,.26,r'cylinder line: mixing coordinate $\alpha$ is free',10,T)
q=np.linspace(0,1,101);line(5.35+2*q+1.6*q*q,.67+2.08*q-.15*q*q,O,1.6,'--');pt(5.35,.67)
tx(4.38,.98,'candidate contact',9,ha='right');line([4.49,5.28],[.98,.73],G,.7)
tx(9.85,2.74,'candidate curve after two cuts',10,O)
done('attachment')
art(4.25)
for x,t,formula in [(3,'Reference ruler',r'$-2N K_{12}=U+V$'),(10.6,'Deformed ruler',r'$-2\sqrt{d_3}\,N\widehat K_{12}=d_1 U+d_2 V$')]:
 tx(x,3.84,t,12.5,bold=True)
 t0=np.linspace(-1,1,51)
 for z in [-.8,-.4,0,.4,.8]:line(x+1.35*t0+.37*z,2.02+.35*z+.17*t0*t0,T if x<4 else O,.75)
 for z in [-1,-.5,0,.5,1]:line(x+1.35*z+.37*t0,2.02+.35*t0+.17*z*z,T if x<4 else O,.75)
 arr(x,2.02,x,2.98,G);arr(x,2.02,x+.77,2.02,G);tx(x+.97,1.78,'u',10);arr(x,2.02,x+.26,2.37,G)
 tx(x,1.0,formula,15)
tx(7,.24,r'On the leaf:   $\partial_v(A^4p)=0$    and    $\partial_u(B^4q)=0$',12)
done('leafshear')
art(3.95)
tx(2.2,3.54,'Two families of leaves',10,bold=True);tx(7.12,3.54,'A screw orbit',10,bold=True);tx(11.8,3.54,'Orbit quotient',10,bold=True)
for x in [-.3,.3]:
 poly([(1+x,1.5),(3.1+x,1.73),(3.1+x,2.51),(1+x,2.28)],T,L)
for x in [0,.5]:
 poly([(1.82+x,1.22),(2.42+x,1.71),(2.42+x,2.91),(1.82+x,2.42)],O,'none')
t=np.linspace(0,3.2*np.pi,190);line(7.2+.69*np.cos(t),1.05+.17*t+.17*np.sin(t),O,1.7);line([7.2,7.2],[.87,3],G,.7,'--')
arr(10.65,1.03,13.48,1.03);arr(10.65,1.03,10.65,2.97);pt(12.06,1.96,T);tx(12.08,2.40,'one orbit',9);tx(12.5,.73,r'radius $r$',9)
tx(6.86,.24,r'$L(r)=\sqrt{\omega^2r^2+\tau^2}$   supplies a scalar length on the quotient.',10)
done('screw-quotient')
art(3.3)
def net(x,y):
 for b in [-.62,-.30,0,.30,.62]:a.add_patch(Ellipse((x,y+b),2.02*np.sqrt(1-(b/.9)**2),.30,fc='none',ec=T,lw=.8))
 for w in [.28,.68,1.04]:a.add_patch(Ellipse((x,y),2*w,1.8,fc='none',ec=T,lw=.7))
net(2.25,1.63)
for y in [.88,1.34,1.80,2.26]:a.add_patch(Ellipse((7.15,y),2.08,.35,ec=T,fc='none',lw=.8))
arr(7.15,.59,7.15,2.7,O)
t=np.linspace(.18,1,90)
for ang in np.arange(0,360,45):line(11.76+t*np.cos(np.deg2rad(ang)+.63*np.log(t)),1.62+t*np.sin(np.deg2rad(ang)+.63*np.log(t)),O,.85)
tx(2.25,3.02,'Orthogonal spherical net',10,bold=True);tx(7.14,3.02,'Parallel director',10,bold=True);tx(11.77,3.02,'Transverse development',10,bold=True)
tx(2.25,.22,'Kinematic example',9);tx(7.14,.22,'After fixed-axis rigidity',9);tx(11.77,.22,'Logarithmic shear',9)
done('orthogonal-axis')
art(3.55)
tx(2.4,3.18,'Three twisting fields',10,bold=True)
for j in range(3):plane(2.40,2.54-.66*j,True,j)
tx(2.40,.54,'kinematic hypothesis',9)
arr(4,1.78,5.9,1.78);tx(4.93,2.12,r'$S(\mathbf{X})$',11)
a.add_patch(Ellipse((9.32,1.80),5.58,2.33,ec=T,fc=L,lw=1));q=np.linspace(0,1,80);line(7.45+3.0*q,1.25+.69*q+.26*np.sin(4*q),O,1.8)
pt(8.8,1.91,O);tx(9.55,2.59,'complex compatibility locus',9,T);tx(10.0,1.02,'actual real readings',9,O)
tx(8.96,.34,'Three frame derivatives and one change of scale',9)
done('three-fields')
art(4.6);tx(3,4.30,'Reference development',11,bold=True);tx(9.12,4.30,'Current development',11,bold=True);tx(12.59,4.30,'Quotient',10,bold=True)
for j,name in enumerate(['translation','rotation','screw','rotating dilation']):
 y=3.52-.91*j
 tx(.18,y,name,8.9,ha='left')
 for x,c,k in [(4.08,T,1),(9.18,O,.83)]:
  q=np.linspace(0,1,100)
  if j==0:arr(x-.86,y,x+.8,y,c)
  if j==1:a.add_patch(Ellipse((x,y),1.88*k,.52,fc='none',ec=c,lw=1.4))
  if j==2:line(x-1+2*q,y+.21*np.sin(4*np.pi*q)*k,c,1.6)
  if j==3:line(x+.85*np.exp(-1.92*q)*np.cos(3.4*np.pi*q),y+.36*np.exp(-1.92*q)*np.sin(3.4*np.pi*q),c,1.4)
 arr(5.8,y,7.45,y,G);tx(12.5,y,['plane','meridian','orbit plane','sphere'][j],9)
done('paired-generators')
art(3.7)
for y in [.70,2.91]:a.add_patch(Ellipse((3.30,y),2.15,.42,fc='none',ec=T,lw=1))
line([2.225,2.225],[.7,2.91],T);line([4.375,4.375],[.7,2.91],T);line([3.30,3.30],[.41,3.20],G,.85,'--')
tx(1.34,3.22,'polar ray',9);line([1.91,3.27],[3.2,3.13],G,.65)
q=np.linspace(0,1,140);line(3.30+(1.02-.88*q)*np.cos(2*np.pi*q),1.12+.94*q+.11*np.sin(2*np.pi*q),O,1.8)
arr(3.30,1.05,4.36,1.05,G);tx(3.92,.72,r'$u$',10)
tx(9.5,2.77,'Director approaching the polar ray',11,bold=True)
tx(9.5,1.93,r'$\mathrm{div}\,\mathbf{e}=e_u/u+O(1)$',13);tx(9.5,1.08,r'$d\log|h|/du=-2/u+O(1)$',13)
tx(7,.20,'Hypothetical polar end on the lifted angular chart',9)
done('polar-tube')
art(3.0)
for x,title in [(2.25,'6 to 5: endpoint'),(6.96,'5 to 4: twist line'),(11.7,'4 to 3: cylinder')]:tx(x,2.70,title,10,bold=True)
for x in [2.25,6.96]:
 poly([(x-1.45,.69),(x+1.4,.69),(x+.05,2.16)],G,'none')
pt(.80,.69,O);tx(2.25,.28,r'$[1:0:0]$',10)
line([5.51,8.36],[.69,.69],O,2.4);tx(6.96,.28,r'$[U:V:0]$',10)
line([10.32,13.15],[.72,.72],T);q=np.linspace(0,1,45);line(11.25+.90*q, .72+1.27*q*q,O,1.3,'--');pt(11.25,.72);tx(11.68,.28,r'free center $\alpha$',10)
done('boundary-witnesses')
art(3.75)
for x,span,ttl in [(3.1,(.26,3.72),'Angular sector'),(10.7,(0,2*np.pi),'Full annulus')]:
 q=np.linspace(*span,150);tx(x,3.46,ttl,11,bold=True)
 for r in [.63,1.25]:line(x+r*np.cos(q),1.80+r*np.sin(q),T,1.1)
 if x<4:
  for ang in span:line([x+.63*np.cos(ang),x+1.25*np.cos(ang)],[1.8+.63*np.sin(ang),1.8+1.25*np.sin(ang)],T)
 rr=.93;q1=np.linspace(span[0]+.2,span[1]-.18,160);xx=x+rr*np.cos(q1);yy=1.80+rr*np.sin(q1);line(xx,yy,O);arr(xx[-7],yy[-7],xx[-1],yy[-1],O)
tx(3.1,.17,'one angular chart',10);tx(10.7,.17,r'one circuit: $\Delta p_W=4\pi\Sigma_{r\theta}$',10)
done('pressure-period')

# The motion gallery and both orbit diagrams have a separate parameterized construction.
if not __import__('os').environ.get('PAPER_SELECTED_ART'):
 import runpy
 runpy.run_path(str(out/'render_motion.py'))
