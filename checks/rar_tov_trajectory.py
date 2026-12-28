import numpy as np
from scipy.integrate import solve_ivp
from scipy.optimize import brentq
from numpy.polynomial.legendre import leggauss
k=1/np.sqrt(3); z=4*k/(1+6*k+k*k);xi=4*k/(1+8*k+3*k*k);Y=3*xi;h=(1+5*k)/(2*k);b=h*(1-z)
def U(x):return h*(z-x)+b*np.log((1-z)/(1-x))
def J(y):return y-z-z*np.log(y/z)
E=J(Y); XL=brentq(lambda x:U(x)-E,z,1-1e-10);XS=brentq(lambda x:U(x)+J(x)-E,z,XL)
def run(uc,N=160,rtol=2e-10):
 nodes,weights=leggauss(N);t=(nodes+1)/2;wt=weights/2
 def eos(u):
  u=max(float(u),1e-14);beta=1/(1-u);Q=beta*u;q=Q*t*t;sig=np.sqrt(q*(q+2));f=-np.expm1(u*(t*t-1))/(1+np.exp(u*(t*t-1)));mu=wt*2*Q*t*f
  A=np.sum(mu*sig**3);B=np.sum(mu*sig);C=np.sum(mu/sig)
  return A+B,A/(3*(A+B)),(4*A/3+B)/(4*A+5*B+C),beta
 rhoc,wc,_,bc=eos(uc);s0=-10.;e=np.exp(2*s0)
 def rhs(s,v):
  x,u=v;rho,w,a,beta=eos(u);y=np.exp(2*s)*rho/rhoc
  return [y-x,-(x+w*y)/(2*beta*(1-x))]
 def stop(s,v):return v[1]-1e-8
 stop.terminal=True;stop.direction=-1
 sol=solve_ivp(rhs,(s0,30),[e/3,uc-e*(1/3+wc)/(4*bc)],rtol=rtol,atol=1e-12,max_step=.04,events=stop,dense_output=True)
 ss=np.linspace(s0,sol.t[-1],6000);x,u=sol.sol(ss);rh,ww,aa,bb=np.array([eos(v) for v in u]).T;y=np.exp(2*ss)*rh/rhoc
 V=U(x)+J(y);P=U(np.maximum(x,z))+J(np.maximum(y,z));fr=y*(2-(1+ww)/(2*aa)*(x+ww*y)/(1-x));fk=y*(2-(1+k)/(2*k)*(x+k*y)/(1-x))
 dV=h*(x-z)/(1-x)*(y-x)+(1-z/y)*fr
 return dict(s=ss,x=x,y=y,u=u,V=V,P=P,dV=dV,fr=fr,fk=fk,end=sol.t[-1],success=sol.success)
# Reproduce the figure with: python3 rar_tov_trajectory.py (NumPy/SciPy/Matplotlib).
def draw():
 import matplotlib
 matplotlib.use('Agg')
 import matplotlib.pyplot as plt
 from matplotlib.lines import Line2D
 from matplotlib.patches import Patch
 from pathlib import Path
 plt.rcParams.update({'font.family':'DejaVu Sans','font.size':10,'axes.titlesize':13,'mathtext.fontset':'dejavusans','pdf.fonttype':42})
 d=run(.99);s,x,y=d['s'],d['x'],d['y'];im=np.argmax(x);sm=s[im]
 # Locate the two intersections with the ordinary V=E oval by interpolation.
 events=[]
 for i in np.flatnonzero(np.diff(np.sign(d['V']-E))):
  f=(E-d['V'][i])/(d['V'][i+1]-d['V'][i]);events.append((s[i]+f*(s[i+1]-s[i]),x[i]+f*(x[i+1]-x[i]),y[i]+f*(y[i+1]-y[i])))
 red='#b63722';blue='#2454a3';green='#227d59';purple='#75439b'
 fig=plt.figure(figsize=(15.5,9),facecolor='white')
 gs=fig.add_gridspec(2,2,width_ratios=[1.27,1],height_ratios=[1,1.05],left=.06,right=.98,bottom=.20,top=.85,wspace=.24,hspace=.35)
 ax=fig.add_subplot(gs[:,0]);av=fig.add_subplot(gs[0,1]);at=fig.add_subplot(gs[1,1]);at.axis('off')
 fig.suptitle('RAR–TOV trajectory and the filled Lyapunov barrier',fontsize=21,y=.968,fontweight='bold')
 fig.text(.5,.918,r'Numerical example: $\kappa=1$, $\chi=1$, $u_c=0.99$   |   Comparator: $k_*=1/\sqrt{3}$',ha='center',fontsize=12)
 # Filled set, clipped to the physical wedge.
 xx=np.linspace(0,XL,850)
 gamma=np.array([Y if q<=z else brentq(lambda v:J(v)-(E-U(q)),z,Y) if q<XL-1e-12 else z for q in xx])
 top=np.minimum(gamma,3*xx)
 ax.fill_between(xx,0,top,color='#e0eff4',zorder=0)
 q0=np.linspace(0,z,300);ax.fill_between(q0,0,np.minimum(z,3*q0),color='#f4eed8',zorder=1)
 # Ordinary oval (both branches), distinct from the filled-set boundary.
 xl=brentq(lambda q:U(q)-E,0,z);xo=np.linspace(xl,XL,800);rem=np.maximum(0,E-U(xo))
 yl=np.array([brentq(lambda v:J(v)-a,1e-10,z) if a>1e-13 else z for a in rem])
 yh=np.array([brentq(lambda v:J(v)-a,z,Y) if a>1e-13 else z for a in rem])
 ax.fill_between(xo,yl,yh,color='#becbd5',alpha=.48,zorder=2)
 ax.plot(xo,yl,'--',color='#6c7680',lw=1.6,zorder=3)
 ax.plot(xo[xo<=z],yh[xo<=z],'--',color='#6c7680',lw=1.6,zorder=3)
 ax.plot([xi,z],[Y,Y],color=green,lw=3,zorder=4)
 ax.plot(xx[xx>=z],gamma[xx>=z],color=blue,lw=3,zorder=4)
 ax.plot([XL,XL],[0,z],color=purple,lw=3,zorder=4)
 ax.plot([0,.40],[0,1.2],color='#7f8991',lw=1.3,ls=':')
 ax.plot([0,.75],[0,.75],color='#a27e20',lw=1.4,ls='-.')
 ax.axhline(z,color='#aab0b5',lw=.8,ls=':');ax.axvline(z,color='#aab0b5',lw=.8,ls=':')
 ax.plot([XS,XS],[0,XS],color=blue,lw=1,ls=':')
 ax.plot(x,y,color=red,lw=2.2,zorder=6)
 # Arrows use actual tangent direction of the computed path.
 for sp in [-1.5,.1,1.9,4.7,8.7,10.2]:
  i=np.searchsorted(s,sp);j=min(i+45,len(s)-1)
  ax.annotate('',xy=(x[j],y[j]),xytext=(x[i],y[i]),arrowprops=dict(arrowstyle='-|>',color=red,lw=1.5,mutation_scale=12),zorder=7)
 for label,(se,xe,ye),offset in zip(['A','B'],events,[(-.085,.12),(-.07,-.13)]):
  ax.scatter(xe,ye,s=42,color=red,edgecolor='white',zorder=8)
  ax.annotate(label,xy=(xe,ye),xytext=(xe+offset[0],ye+offset[1]),fontsize=12,fontweight='bold',color=red,arrowprops=dict(arrowstyle='-',color=red))
 ax.scatter([XS],[XS],color=blue,s=45,zorder=8)
 ax.annotate(r'$D=(X_*,X_*)$',(XS,XS),(.49,.82),arrowprops=dict(arrowstyle='-',color=blue),color=blue,fontsize=11)
 ax.scatter([x[im]],[y[im]],color=red,s=35,zorder=8)
 ax.annotate(r'$M$: maximum $x$',(x[im],y[im]),(.52,.37),arrowprops=dict(arrowstyle='-',color=red),color=red,fontsize=10)
 ax.text(.055,.075,r'$\mathcal{P}=0$',color='#796d3f',fontsize=13)
 ax.text(.10,.98,r'$y=3x$',color='#606970',rotation=63)
 ax.text(.54,.575,r'$y=x$',color='#8c6d20',rotation=34)
 ax.text(.397,1.075,'1  Horizontal cap',ha='center',color=green,fontweight='bold',fontsize=10)
 ax.annotate('2  Upper arc',(.60,float(np.interp(.60,xx,gamma))),(.57,1.14),color=blue,ha='center',arrowprops=dict(arrowstyle='-',color=blue),fontweight='bold',fontsize=10)
 ax.text(.705,.19,'3  Vertical side',rotation=90,color=purple,fontweight='bold',fontsize=10)
 # Inward normal components, not complete vector-field arrows.
 ax.annotate('',(.415,Y-.10),(.415,Y-.005),arrowprops=dict(arrowstyle='-|>',color=green,lw=1.5))
 ax.annotate('',(XL-.075,.19),(XL-.003,.19),arrowprops=dict(arrowstyle='-|>',color=purple,lw=1.5))
 ax.set(xlim=(0,.76),ylim=(0,1.20),xlabel=r'$x=2Gm/(rc^2)$',ylabel=r'$y=8\pi Gr^2\rho/c^2$')
 ax.set_title('Phase plane: arrows follow increasing radius',loc='left',pad=13)
 ax.spines[['top','right']].set_visible(False)
 ax.legend(handles=[Line2D([],[],color=red,lw=2,label='Computed RAR–TOV trajectory'),Patch(facecolor='#e0eff4',label=r'Filled barrier $\mathcal{B}\cap\{y\leq3x\}$'),Patch(facecolor='#becbd5',label=r'Ordinary sublevel $V\leq E$'),Line2D([],[],color='#6c7680',ls='--',label='Oval portions that are not barrier boundaries')],loc='upper left',bbox_to_anchor=(0,-.12),frameon=False,ncol=2,fontsize=8.5,columnspacing=1.3)
 # Show V growth through the lower oval and the bounded truncated potential.
 av.fill_between(s-sm,0,2.6,where=y<z,color='#f4eed8',alpha=.7)
 av.plot(s-sm,d['V']/E,color='#65727b',lw=1.9,label=r'$V/E=(U+J)/E$')
 av.plot(s-sm,d['P']/E,color=blue,lw=2.1,label=r'$\mathcal{P}/E$ (filled potential)')
 av.axhline(1,color='#333333',lw=1,ls='--');av.text(-.6,1.07,'Barrier level = 1',fontsize=9)
 for label,(se,xe,ye) in zip(['A','B'],events):
  av.scatter([se-sm],[1],color=red,s=30,zorder=5);av.annotate(label,(se-sm,1),xytext=(4,10),textcoords='offset points',color=red,fontweight='bold')
 av.set(xlim=(-4,d['end']-sm),ylim=(0,2.6),xlabel=r'$s-s_M$ (logarithmic radius)',ylabel='Potential / barrier level')
 av.set_title('Leaving the oval does not mean leaving the barrier',loc='left',pad=12,fontsize=11)
 av.spines[['top','right']].set_visible(False);av.legend(loc='upper center',frameon=False,fontsize=9)
 av.text(.02,.94,r'Pale background: $y<z_*$',transform=av.transAxes,fontsize=9,va='top',color='#796d3f')
 # Explanatory panel.
 at.text(0,1,'Why the three boundary pieces trap the orbit',fontsize=12.5,fontweight='bold',va='top')
 blocks=[(.87,green,'1  Horizontal cap',r'$\mathcal{P}\,\prime=(1-z_*/Y_*)F_{\rm R}<0$'),(.68,blue,'2  Upper Lyapunov arc',r'$\mathcal{P}=V,\quad V\,\prime<0\quad(y\geq z_*)$'),(.49,purple,'3  Right vertical side',r'$\mathcal{P}\,\prime=U\,\prime(X^{\rm L})(y-X^{\rm L})<0$')]
 for pos,col,title,eq in blocks:
  at.text(0,pos,title,color=col,fontweight='bold',fontsize=10.5,va='top');at.text(.03,pos-.085,eq,fontsize=12,va='top')
 at.text(0,.27,'A: entry into the ordinary oval.  B: lower exit.',color=red,fontsize=10,fontweight='bold')
 at.text(0,.18,r'Below $y=z_*$, $V$ can rise; the filled potential stays bounded.',fontsize=9.7)
 at.text(0,.08,r'At a maximum of $x$, $x\,\prime=y-x=0$: the orbit meets $y=x$.',fontsize=9.7)
 at.text(0,-.02,r'The diagonal hits the upper barrier at $D$, giving $x<X_*$.',fontsize=9.7)
 fig.text(.06,.035,r'$X_*=0.673438592838\ldots\quad<\quad X^{\rm L}=0.687921252029\ldots$     |     Example: $\max x\approx0.492657$',fontsize=10)
 fig.text(.06,.009,'Illustrative numerical orbit, not a Lean-certified trajectory. Integrated to u = 10⁻⁸; no vacuum exterior is drawn.  r₀ = c / √(8πGρc).',fontsize=8.4,color='#50555a')
 out=Path(__file__).resolve().parent
 fig.savefig(out/'RAR-TOV-trajectory-and-barrier.png',dpi=180)
 fig.savefig(out/'RAR-TOV-trajectory-and-barrier.pdf')
 print('Saved figure',out)

if __name__=='__main__':
 draw()
