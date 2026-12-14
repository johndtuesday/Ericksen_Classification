"""Vector figures for the Euclidean generators and quotient. Coordinates parametrise a static geometry."""
from pathlib import Path
import numpy as np
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.patches import FancyArrowPatch, Polygon, Rectangle
from matplotlib import rcParams
rcParams.update({'font.family':'DejaVu Sans','mathtext.fontset':'stix','font.size':10,'pdf.fonttype':42})
out=Path(__file__).resolve().parent
ref='#12646D';cur='#914327';ink='#27363b';gray='#52636b'
def axgrid(n,w,h):
 f,axes=plt.subplots(1,n,figsize=(w,h),layout=None)
 f.subplots_adjust(left=.02,right=.98,bottom=.09,top=.82,wspace=.12)
 for a in axes:
  a.set_aspect('equal');a.axis('off')
 return f,axes
def proj(x,y,z):return np.asarray(x)+.36*np.asarray(y),np.asarray(z)+.29*np.asarray(y)
def orbit(a,r,j,k,col,style='-',start=0,end=2*np.pi,num=241,width=1.6):
 t=np.linspace(start,end,num)
 x,y=proj(r*np.cos(t),r*np.sin(t),j+k*t)
 a.plot(x,y,style,color=col,lw=width)
 return x,y
def axis(a,lo,hi):a.plot([0,0],[lo,hi],':',color=gray,lw=.85)
def cyl(a,r,lo,hi):
 for z in [lo,hi]:orbit(a,r,z,0,'#87989a',width=.63)
 for h in [-1,1]:a.plot([h*r*1.063]*2,[lo+.098*h*r,hi+.098*h*r],color='#a6aeaf',lw=.65)
def arrow(a,x,y,dx,dy,col):a.annotate('',(x+dx,y+dy),(x,y),arrowprops=dict(arrowstyle='-|>',color=col,lw=1.25,shrinkA=0,shrinkB=0))
# At manuscript width the two class names are the first level of type.
# The gutter and the two header bands also distinguish the groups in grayscale.

f = plt.figure(figsize=(7.0, 1.97))
left_margin = .012
right_margin = .012
gutter = .032
column = (1 - left_margin - right_margin - gutter) / 5
groups = [
    (left_margin, 3, 'Killing fields', r'$\gamma=0$'),
    (left_margin + 3 * column + gutter, 2, 'Proper homotheties', r'$\gamma\ne 0$')
]
aa = []
for left, count, name, rate in groups:
    right = left + count * column
    f.add_artist(Rectangle((left, .813), right-left, .158,
                           transform=f.transFigure, facecolor='#eaf1f1', edgecolor='none'))
    f.add_artist(plt.Line2D([left, right], [.813, .813], transform=f.transFigure,
                            color='#58757a', lw=.75))
    f.text((left+right)/2, .892, f'{name}  ({rate})', ha='center', va='center',
           fontsize=11.3, fontweight='semibold', color=ink)
    for i in range(count):
        a = f.add_axes([left + i * column + .004, .143, column - .008, .505])
        a.set_aspect('equal')
        a.axis('off')
        a.set(xlim=(-1.55, 1.55), ylim=(-1.35, 1.7))
        aa.append(a)

labels = ['Translation', 'Rotation', 'Screw', 'Pure dilation', 'Rotating dilation']
for a, label in zip(aa, labels):
    center = a.get_position().x0 + a.get_position().width / 2
    f.text(center, .73, label, fontsize=10.3, ha='center', va='center', color=ink)
a=aa[0]
for h in [-.9,0,.9]:arrow(a,-.95,h,1.85,.45,ref)
a=aa[1];axis(a,-1.05,1.5)
for z in [-.65,.15,.95]:orbit(a,.98,z,0,ref)
a=aa[2];cyl(a,.80,-1.05,1.2);axis(a,-1.2,1.5)
orbit(a,.8,-.95,.16,ref,end=4*np.pi)
a.annotate('',(1.18,.055),(1.18,-.95),arrowprops=dict(arrowstyle='<->',lw=.9,color=ink))
a.text(1.33,-.47,'P',va='center',fontsize=10)
a=aa[3]
for t in np.linspace(.2,6.48,7)[:-1]:arrow(a,.23*np.cos(t),.23*np.sin(t),.98*np.cos(t),.98*np.sin(t),ref)
a.plot(0,0,'o',ms=3,c=ink)
a=aa[4]
for offset in (0,np.pi):
 t=np.linspace(-1.1*np.pi,1.1*np.pi,130);r=.55*np.exp(.23*t);a.plot(r*np.cos(t+offset),r*np.sin(t+offset),c=ref,lw=1.45)
a.plot(0,0,'o',ms=3,c=ink)
descriptions = ['parallel lines', 'coaxial circles', 'axial rise per turn',
                'rays from a center', 'equatorial section']
for a, description in zip(aa, descriptions):
    center = a.get_position().x0 + a.get_position().width / 2
    f.text(center, .075, description, fontsize=8.3, color=gray, ha='center', va='center')
f.savefig(out/'motion-gallery.pdf', metadata={'CreationDate': None, 'ModDate': None})
plt.close(f)

f,(a,b)=axgrid(2,7,2.55)
a.set(xlim=(-1.8,1.8),ylim=(-1.35,1.65));a.set_title('Screw orbits in one Euclidean body',fontsize=11)
axis(a,-1.2,1.7)
for r,z,style in [(1,-.75,'-'),(.54,-1.02,'--'),(1.23,-.2,'-.')]:
 orbit(a,r,z,.16,ref,style,end=2.9*np.pi)
 a.plot(r,z,'o',c=ref,ms=4)
b.set_title(r'Transverse section  $\theta=0$',fontsize=11)
b.set(xlim=(-.36,1.85),ylim=(-1.35,1.65));arrow(b,0,-1.19,1.72,0,ink);arrow(b,0,-1.19,0,2.47,ink)
b.text(1.72,-1.3,'r',va='top');b.text(-.1,1.27,r'$\zeta$',ha='right')
for r,z,lbl in [(1,-.75,'A'),(.54,-1.02,'B'),(1.23,-.2,'C')]:
 b.plot(r,z,'o',c=ref,ms=4);b.text(r+.08,z+.05,lbl);a.text(r+.07,z-.13,lbl,fontsize=9)
f.text(.48,.54,'one point\nper orbit',ha='center',va='center',fontsize=10);f.add_artist(FancyArrowPatch((.44,.39),(.53,.39),transform=f.transFigure,arrowstyle='-|>',mutation_scale=11,color=ink))
f.savefig(out/'screw-quotient.pdf',bbox_inches='tight',pad_inches=.07);plt.close(f)
f,(a,b)=axgrid(2,7,2.4)
for axisplot,rad,k,col,title in [(a,.8,.25,ref,'Material screw'),(b,1.04,.25/(1.3**2),cur,'Current screw')]:
 axisplot.set(xlim=(-1.55,1.6),ylim=(-1.3,1.65));axisplot.set_title(title,fontsize=12)
 low=-.9 if axisplot is a else -.9/(1.3**2)
 cyl(axisplot,rad,low,low+2.5*np.pi*k);axis(axisplot,-1.1,1.6)
 x,y=orbit(axisplot,rad,low,k,col,end=2.5*np.pi)
 for t,lab,dx,dy in [(0,'0',.09,-.18),(np.pi,r'$\pi$',-.23,.05),(2*np.pi,r'$2\pi$',.06,.10)]:
  xx,yy=proj(rad*np.cos(t),rad*np.sin(t),low+k*t);axisplot.plot(xx,yy,'o',ms=4,c=col);axisplot.text(xx+dx,yy+dy,lab,fontsize=9)
f.text(.50,.55,r'$\chi$',ha='center',fontsize=15);f.add_artist(FancyArrowPatch((.44,.49),(.56,.49),transform=f.transFigure,arrowstyle='-|>',mutation_scale=12,color=ink))
f.savefig(out/'paired-generators.pdf',bbox_inches='tight',pad_inches=.07);plt.close(f)
# Each panel is a bracket measurement in its own cyclic plane. The normal
# separation is exaggerated; the three panels are kinematic tests.
f,ax=axgrid(3,7.4,1.65)
for i,a in enumerate(ax):
 j=(i+1)%3+1;k=(i+2)%3+1
 a.set(xlim=(-.4,3.15),ylim=(-.4,1.9));a.set_title(rf'Director $\mathbf{{N}}_{i+1}$',fontsize=11)
 o=np.array([0.,0.]);u=np.array([1.3,0.]);v=np.array([.52,.52]);w=np.array([0,.65])
 a.add_patch(Polygon([o-.19,u*1.3-.19,u*1.3+v*1.35-.19,v*1.35-.19],fc='#eff4f4',ec='#74898c',lw=.7))
 a.plot([o[0],u[0],(u+v+w)[0]],[o[1],u[1],(u+v+w)[1]],'-',c=ref,lw=1.35)
 a.plot([o[0],v[0],(u+v)[0]],[o[1],v[1],(u+v)[1]],'--',c=cur,lw=1.35)
 a.plot([1.82]*2,[.52,1.17],':',c=ink);a.plot([1.82]*2,[.52,1.17],'o',c=ink,ms=3)
 a.text(1.96,.77,rf'$\propto h_{i+1}\,\epsilon_{j}\epsilon_{k}$',fontsize=9.4)
 a.text(.48,-.17,rf'paired steps {j}, {k}',ha='center',va='top',fontsize=8.5)
f.savefig(out/'three-fields.pdf',bbox_inches='tight',pad_inches=.07);plt.close(f)
