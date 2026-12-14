"""Render exact transverse sections and local surface patches for the figure revision.
Run with Python, numpy and matplotlib. All coordinates label a static placement.
"""
from pathlib import Path
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import Arc, Polygon
from matplotlib.lines import Line2D
out=Path(__file__).resolve().parent
plt.rcParams.update({'font.family':'DejaVu Sans','mathtext.fontset':'stix','font.size':10,'pdf.fonttype':42})
ref,cur,ink,gray='#116571','#98482f','#213640','#536670'
def setup(rows,cols,size,**kwargs):
 f,axes=plt.subplots(rows,cols,figsize=size,squeeze=False)
 for a in axes.flat:a.axis('off');a.set_aspect('equal')
 return f,axes
def finish(f,name):
 f.savefig(out/('review_'+name+'.pdf'),bbox_inches='tight',pad_inches=.055);plt.close(f)
def line(a,p,q,c=ink,**kw):
 a.plot([p[0],q[0]],[p[1],q[1]],color=c,**kw)
def arrow(a,p,q,c=ink,lw=1.5):
 a.annotate('',q,p,arrowprops=dict(arrowstyle='-|>',color=c,lw=lw,shrinkA=0,shrinkB=0,mutation_scale=9))
def proj(v):
 x,y,z=np.asarray(v).T
 return np.asarray([.86*x-.50*y,.29*x+.49*y+.83*z]).T
def closed(a,p,c=ref,fill='#e6f0ef'):
 a.add_patch(Polygon(p,closed=True,edgecolor=c,facecolor=fill,linewidth=.95))
def patch(a,c,t,b,color):
 closed(a,proj([c-t-b,c+t-b,c+t+b,c-t+b]),color)
def txt(a,x,y,text,**kw):a.text(x,y,text,ha=kw.pop('ha','center'),va=kw.pop('va','center'),**kw)
def atlas_proj(v):
 x,y,z=np.asarray(v).T
 return np.asarray([.38*x+.85*y,-.61*x+.18*y+.82*z]).T
def grid(a,func,c,nu=4,nv=4):
 v=np.linspace(-1,1,71)
 for t in np.linspace(-1,1,nu):
  q=atlas_proj(func(v,0*v+t));a.plot(*q.T,c=c,lw=.8)
 for t in np.linspace(-1,1,nv):
  q=atlas_proj(func(0*v+t,v));a.plot(*q.T,c=c,lw=.8)
def unit(t):return np.array([np.cos(t),np.sin(t),0.])
ez=np.array([0.,0.,1.])
f,aa=setup(1,3,(7.45,2.18));f.subplots_adjust(wspace=.07,top=.80,bottom=.10)
for a,head in zip(aa[0],['Meridional leaves','Parallel leaves','Turning director']):
 a.set(xlim=(-1.24,1.58),ylim=(-.7,2.15));a.set_title(head,fontsize=10.5,weight='semibold')
a=aa[0,0];a.set(xlim=(-1.48,1.94),ylim=(-1.12,2.02))
for ang in [-.75,0,.88]:
 c=1.0*unit(ang);patch(a,c,.60*unit(ang),.66*ez,ref);arrow(a,proj(c),proj(c+.72*unit(ang+np.pi/2)),cur)
line(a,proj(-.68*ez),proj(1.3*ez),gray,ls=':',lw=.75)
a=aa[0,1]
for j in [-1,0,1]:
 c=np.array([.60*j,0,.62+.10*j]);patch(a,c,.54*np.array([0,1,0]),.61*ez,ref);arrow(a,proj(c),proj(c+.63*unit(0)),cur)
a=aa[0,2];line(a,proj(np.array([0.,0.,-.24])),proj(2.24*ez),gray,ls=':',lw=.95)
for i,t in enumerate([0,np.pi/3,2*np.pi/3]):
 c=.93*i*ez;n=unit(t);patch(a,c,.48*unit(t+np.pi/2),.25*ez,ref);arrow(a,proj(c),proj(c+.86*n),cur)
 txt(a,1.15,proj(c)[1],['$kz=0$','$kz=\u03c0/3$','$kz=2\u03c0/3$'][i],fontsize=9)
for a,t in zip(aa[0],[r'$\mathbf{n}=\mathbf{e}_\theta$, off axis',r'$\mathbf{n}=\mathbf{e}_x$',r'$\mathbf{n}=(\cos kz,\sin kz,0)$']):
 txt(a,.5,-.06,t,transform=a.transAxes,fontsize=10)
finish(f,'planes')
# Four rows of local surface patches. Draw coordinate grids with gamma=0 in the first two rows.
f,ax=setup(4,2,(6.8,3.88));f.subplots_adjust(left=.13,right=.94,top=.90,bottom=.08,hspace=.12,wspace=.16)
def rect(u,v):return np.stack([0*u,1.30*u,.79*v],axis=-1)
def tube(u,v):
 t=.58*u+.13
 return np.stack([1.68*(np.cos(t)-1),1.68*np.sin(t),.79*v],axis=-1)
def sphere(u,v):
 t=.77*u+.05;p=.50*v+.12
 return np.stack([1.56*(np.cos(p)*np.cos(t)-1),1.56*np.cos(p)*np.sin(t),1.56*np.sin(p)],axis=-1)
for j,h in enumerate(['Material level','Current level']):
 ax[0,j].set_title(h,color=(ref,cur)[j],fontsize=13,weight='semibold',pad=7)
for i,pair in enumerate([(rect,tube),(tube,rect),(tube,tube),(sphere,sphere)]):
 for j,fn in enumerate(pair):
  a=ax[i,j];col=(ref,cur)[j];a.set(xlim=(-1.82,1.95),ylim=(-1.25,1.52))
  grid(a,fn,col)
  q=atlas_proj(fn(0.,0.));eps=1.e-5
  d1=atlas_proj((fn(0.,eps)-fn(0.,-eps))/(2*eps)); d2=atlas_proj((fn(eps,0.)-fn(-eps,0.))/(2*eps))
  q1=q+(-.80 if i==3 else .80)*d1;q2=q+.85*d2
  arrow(a,q,q1,ink);arrow(a,q,q2,col)
  label=[['$Z$','$z$'],['$Z$','$z$'],['$Z$','$z$'],[r'$\Theta$',r'$\theta$']][i][j]
  label2=[['$Y$',r'$\theta$'],[r'$\Theta$','$y$'],[r'$\Theta$',r'$\theta$'],[r'$\Phi$',r'$\phi$']][i][j]
  txt(a,q[0]-.45,(-1.0 if i==3 else 1.0),label,fontsize=9)
  txt(a,1.61,.12,label2,fontsize=9)
 y=(ax[i,0].get_position().y0+ax[i,0].get_position().y1)/2
 f.text(.053,y,rf'$\mathcal{{F}}_{i+1}$',size=13,va='center')
 f.text(.50,y,r'$\longrightarrow$',size=13,ha='center',va='center')
finish(f,'atlas')
# Orthogonal level surfaces: a sphere, a cone of fixed colatitude and a meridional half-plane.
f,aa=setup(1,3,(7.2,2.05));f.subplots_adjust(wspace=.05,top=.79,bottom=.10)
t=np.linspace(0,2*np.pi,151)
def circ(a,r,z,c,ls='-',lw=.85):
 arr=proj(np.stack([r*np.cos(t),r*np.sin(t),z+0*t],axis=-1));a.plot(*arr.T,color=c,ls=ls,lw=lw)
for a,h in zip(aa[0],['Spheres','Cones','Meridional half-planes']):
 a.set(xlim=(-1.6,1.6),ylim=(-1.4,1.45));a.set_title(h,fontsize=11,weight='semibold')
a=aa[0,0]
for r in [.58,1.16]:
 th=np.linspace(0,np.pi,101)
 a.add_patch(plt.Circle((0,0),r,fill=False,color=ref,lw=1.15))
 circ(a,r,0,ref,ls='--')
a=aa[0,1]
for R in [.46,1.17]:
 h,z=1.65,-.96;rim=proj(np.stack([R*np.cos(t),R*np.sin(t),np.zeros_like(t)+z+h],axis=-1))
 apex=proj(z*ez);dirs=np.arctan2(rim[:,0]-apex[0],rim[:,1]-apex[1])
 a.plot(*rim.T,color=ref,lw=.9)
 for idx in [np.argmin(dirs),np.argmax(dirs)]:line(a,apex,rim[idx],ref,lw=.9)
line(a,proj(-1.15*ez),proj(1.46*ez),gray,ls=':',lw=.8)
a=aa[0,2]
for phi in [-1.12,.18,1.64]:
 d=1.25*unit(phi)
 closed(a,proj([-.9*ez,d-.9*ez,d+.95*ez,.95*ez]),ref,fill='#edf4f3')
line(a,proj(-1.3*ez),proj(1.53*ez),gray,ls=':',lw=.8)
for a,lab in zip(aa[0],[r'$R=\mathrm{const.}$',r'$\Theta=\mathrm{const.}$',r'$\Phi=\mathrm{const.}$']):txt(a,.5,-.06,lab,transform=a.transAxes)
finish(f,'net')
# Polar sections of the log cylinder, measured in current orthonormal axes at r=R0=1, theta=0.
K=np.deg2rad(55);B=np.array([[1,K],[K,1+K*K]])
vals,vec=np.linalg.eigh(B);major=vec[:,1];major*=np.sign(major[0]);minor=np.array([-major[1],major[0]])
ray=np.array([1,K])/np.hypot(1,K)
f,aa=setup(1,3,(7.5,2.06));f.subplots_adjust(left=.025,right=.97,top=.81,bottom=.15,wspace=.12)
for j,(a,title) in enumerate(zip(aa[0],['Material section','Current section','Current tangent plane'])):
 a.set(xlim=(-1.35,1.38),ylim=(-1.25,1.32));a.set_title(title,fontsize=11,weight='semibold')
 if j<2:
  for r in [.36,.68,1,1.21]:a.add_patch(plt.Circle((0,0),r,fill=False,lw=.55,color='#94a2a5'))
  R=np.linspace(.35,1.23,130)
  for n in range(8):
   ang=n*np.pi/4+j*K*np.log(R);a.plot(R*np.cos(ang),R*np.sin(ang),color=(cur if j else ref) if not n else '#9ba8a9',lw=2 if n==0 else .65)
  a.plot(1,0,'o',color=ink,ms=4)
a=aa[0,2];p=np.array([-.36,-.34]);line(a,p+np.array([-.65,0]),p+np.array([1.47,0]),gray,lw=.8,ls=':')
line(a,p-.83*minor,p+.83*minor,ref,lw=.95,ls='--');line(a,p-.53*major,p+1.45*major,ref,lw=1.7)
arrow(a,p,p+1.3*ray,cur,2.0);a.plot(*p,'o',color=ink,ms=3)
txt(a,.39,1.10,'major director',color=ref,fontsize=9);txt(a,1.00,.08,'ray tangent',color=cur,fontsize=9)
txt(a,.98,-.47,r'$\mathbf{e}_r$',fontsize=10);txt(a,-1.02,.35,'minor',color=ref,fontsize=9)
for a,tit in zip(aa[0],[r'$\Theta=0$',r'$\theta=K\log(R/R_0)$',r'$R=R_0,\ \theta=0$']):txt(a,.5,-.10,tit,transform=a.transAxes,fontsize=9)
finish(f,'logcyl')
# A lifted azimuthal strip is separate from both Euclidean polar-ray sketches.
f,aa=setup(1,3,(7.5,2.18));f.subplots_adjust(left=.01,right=.99,wspace=.12,top=.78,bottom=.13)
for j in [0,1]:
 a=aa[0,j];color=(ref,cur)[j];a.set(xlim=(-1.35,1.45),ylim=(-.8,1.65));a.set_title(['Material polar ray','Current polar ray'][j],fontsize=11,weight='semibold')
 for h in [-.38,.67]:
  tt=np.linspace(.20,2*np.pi-.33,100);a.plot(.85*np.cos(tt),h+.24*np.sin(tt),c=color,lw=.75)
 line(a,(-.85,-.38),(-.85,.67),color,lw=.8);line(a,(.8,-.32),(.8,.72),color,lw=.85,ls='--')
 arrow(a,(0,-.68),(0,1.46),ink,1.0)
 if not j:
  arrow(a,(0,.12),(.79,.12),cur,1.4);txt(a,.44,.33,'$u$',color=cur)
 txt(a,-.16,1.37,'$Z$' if j==0 else '$z$',fontsize=9)
a=aa[0,2];a.set(xlim=(-.15,3.55),ylim=(-.8,1.65));a.set_title('Lifted angular coordinate',fontsize=10.4,weight='semibold')
for h in [-.24,.78]:line(a,(0,h),(3.26,h),gray,lw=.9)
for x in [.38,1.50,2.62]:
 line(a,(x,-.24),(x,.78),gray,lw=.75,ls='--')
for x,tt in [(.38,'0'),(1.50,r'$2\pi$'),(2.62,r'$4\pi$')]:txt(a,x,-.43,tt,fontsize=9)
arrow(a,(.18,.24),(3.35,.24),ref);txt(a,1.65,1.03,r'$\widetilde\phi\in\mathbb{R}$',fontsize=10)
finish(f,'polar')
# Orient the full circuit counterclockwise; display the open sector and its cut edges.
f,aa=setup(1,2,(6.9,1.9));f.subplots_adjust(wspace=.30,top=.78,bottom=.14)
for i,a in enumerate(aa[0]):
 a.set(xlim=(-1.47,1.47),ylim=(-1.18,1.18));a.set_title(['Single angular chart','Full annulus'][i],fontsize=11,weight='semibold')
 lo,hi=(.34,4.95) if not i else (0,2*np.pi)
 for r in [.55,1.08]:
  t=np.linspace(lo,hi,140);a.plot(r*np.cos(t),r*np.sin(t),color=ref,lw=1.1)
 if not i:
  for t in [lo,hi]:line(a,.55*unit(t)[:2],1.08*unit(t)[:2],ref,lw=.9)
 t=np.linspace(lo,hi,160) if i else np.linspace(lo+.13,hi-.16,160);a.plot(.81*np.cos(t),.81*np.sin(t),c=cur,lw=1.25)
 t0=2.44;arrow(a,.81*unit(t0)[:2],.81*unit(t0+.17)[:2],cur,lw=1.2)
 txt(a,.5,-.05,['sector primitive',r'positive circuit: $4\pi\Sigma_{r\theta}$'][i],transform=a.transAxes,fontsize=9)
finish(f,'period')
