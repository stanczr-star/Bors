"""Reproduce the two radial profiles and the stationary points in the paper.

Run from the folder containing rar_tov_trajectory.py and reproduce.py.
The output vector figure is written beside the manuscript.
"""
from pathlib import Path
import numpy as np
from scipy.interpolate import CubicSpline
from reproduce import events
from rar_tov_trajectory import run


def locate(uc, nodes, tol):
    d = run(uc, N=nodes, rtol=tol)
    if not d['success'] or abs(d['u'][-1] - 1e-8) > 1e-10:
        raise RuntimeError('Integration did not reach the prescribed event.')
    s, x, y = (d[k] for k in ('s', 'x', 'y'))
    rows = []
    for field, dy in [('y', d['fr']), ('x', y - x)]:
        roots = events(s, dy)
        if len(roots) != (1 if uc < .1 else 3):
            raise RuntimeError('Unexpected number of sampled stationary points.')
        for root in roots:
            rows.append((root, field, float(CubicSpline(s,x)(root)),
                         float(CubicSpline(s,y)(root))))
    rows.sort()
    print(f'u_c={uc:g} nodes={nodes} rtol={tol:g}')
    print('field               s             r/r0                x                y')
    for s0, field, x0, y0 in rows:
        print(f'{field:5s} {s0:15.10f} {np.exp(s0):16.10f} {x0:16.10f} {y0:16.10f}')
    return d, rows


def draw(profiles):
    import matplotlib
    matplotlib.use('Agg')
    import matplotlib.pyplot as plt
    from matplotlib.ticker import FormatStrFormatter
    plt.rcParams.update({
        'font.family': 'serif', 'font.serif': ['DejaVu Serif'],
        'font.size': 8.5, 'axes.titlesize': 9, 'axes.labelsize': 9,
        'mathtext.fontset': 'cm', 'pdf.fonttype': 42,
        'axes.linewidth': .6, 'xtick.major.width': .6, 'ytick.major.width': .6,
        'xtick.major.size': 2.7,'ytick.major.size': 2.7,
        'xtick.direction': 'out', 'ytick.direction': 'out',
        'xtick.labelsize': 8, 'ytick.labelsize': 8,
    })
    fig, axes=plt.subplots(1,2,figsize=(6.1,2.50))
    fig.subplots_adjust(left=.095,right=.986,bottom=.18,top=.855,wspace=.25)
    blue, red='#124e77','#a23816'
    for i, (ax, (d,rows)) in enumerate(zip(axes,profiles)):
        abscissa = np.exp if i == 0 else lambda s: s
        s, x, y=(d[k] for k in ('s','x','y'))
        z=abscissa(s)
        ax.plot(z, y, color=red, linewidth=1.35, linestyle=(0,(4,1.8)))
        ax.plot(z, x, color=blue, linewidth=1.45)
        for s0, field, x0, y0 in rows:
            zz=abscissa(s0)
            yy, color, marker=(y0, red, 'o') if field=='y' else (x0,blue,'s')
            if i==0:
                ax.vlines(zz,0,yy,color=color,linewidth=.7,linestyle=(0,(1.6,2)),alpha=.76)
                label=r'$r_s$' if field=='y' else r'$r_m$'
                ax.annotate(label,(zz,yy),xytext=((5,1) if field=='y' else (5,4)),
                            textcoords='offset points', color=color, fontsize=11)
            ax.plot(zz,yy,marker=marker,ms=4.4,mec='white',mew=.55,color=color,zorder=3)
        ax.grid(axis='y',color='#d9dfe1',lw=.45,zorder=-2)
        ax.set_axisbelow(True)
        ax.spines[['right','top']].set_visible(False)
        if not i:
            ax.set(xlim=(0,.78),ylim=(0,.0218),xticks=[0,.15,.3,.45,.6,.75],
                   yticks=[0,.005,.01,.015,.02],xlabel=r'$r/r_0$')
            ax.yaxis.set_major_formatter(FormatStrFormatter('%.3f'))
            ax.set_title(r'(a)  $u_c=0.01$',loc='left',pad=5)
            ax.text(.53,.0115,r'$x$',color=blue,fontsize=12)
            ax.text(.445,.0035,r'$y$',color=red,fontsize=12)
        else:
            ax.set(xlim=(-3,11),ylim=(0,.745),xticks=[-2,0,2,4,6,8,10],
                   yticks=[0,.2,.4,.6],xlabel=r'$s=\log(r/r_0)$')
            ax.set_title(r'(b)  $u_c=0.99$',loc='left',pad=5)
            ax.text(8.3,.384,r'$x$',color=blue,fontsize=12)
            ax.text(8.35,.122,r'$y$',color=red,fontsize=12)
    out=Path(__file__).resolve().parent.parent/'radial-profiles.pdf'
    fig.savefig(out,metadata={'Title':'Radial profiles of two RAR equilibria',
                               'Author':'Dorota Bors and Robert Stańczy',
                               'CreationDate':None})
    plt.close(fig)


if __name__ == '__main__':
    profiles=[]
    for uc in [.01,.99]:
        d, rows=locate(uc,160,2e-10)
        _, refined=locate(uc,320,2e-11)
        assert [row[1] for row in rows] == [row[1] for row in refined]
        def tabulation(points):
            return np.array([[s0,np.exp(s0),x,y] for s0,_,x,y in points])
        np.testing.assert_array_equal(np.round(tabulation(rows),6), np.round(tabulation(refined),6))
        profiles.append((d,rows))
    draw(profiles)
