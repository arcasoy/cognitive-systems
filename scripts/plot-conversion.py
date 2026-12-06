from pathlib import Path
import numpy as np
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt

out=Path(__file__).resolve().parents[1] / 'papers/cognitive-systems'
out.mkdir(exist_ok=True)
plt.rcParams.update({'font.family':'DejaVu Sans','font.size':10,'axes.spines.top':False,'axes.spines.right':False,'pdf.fonttype':42})
fig,ax=plt.subplots(figsize=(7.3,3.6),layout='constrained')
k=np.linspace(1,6,500);kw=np.linspace(2.01,6,500)
time=lambda k,V: .25*k*k/(k-10/V)
ax.axvspan(1,2,color='#F3ECE3',alpha=.85,zorder=0)
ax.plot(kw,time(kw,5),color='#A45B19',lw=2.2,label='5 W source: $V_0=5$ V')
ax.plot(k,time(k,20),color='#176B87',lw=2.2,label='20 W source: $V_0=20$ V')
ax.scatter([4],[2],color='#A45B19',s=45,zorder=4)
ax.scatter([1,4],[.5,8/7],color='#176B87',s=45,zorder=4,clip_on=False)
ax.annotate('Original optimum\n$K=4$, $T=2$ s',xy=(4,2),xytext=(4.28,2.85),arrowprops={'arrowstyle':'-','color':'#A45B19'},color='#7E4310')
ax.annotate('Inherited ratio\n$T=8/7$ s',xy=(4,8/7),xytext=(4.45,.42),arrowprops={'arrowstyle':'-','color':'#176B87'},color='#14576E')
ax.annotate('Retuned: $K=1$\n$T=1/2$ s',xy=(1,.5),xytext=(1.5,1.0),arrowprops={'arrowstyle':'-','color':'#176B87'},color='#14576E')
ax.text(1.5,3.2,'Infeasible for\n5 W source',ha='center',color='#775E47',fontsize=9)
ax.set(xlim=(.95,6),ylim=(0,4.4),xlabel='Voltage conversion ratio $K$',ylabel='Completion time $T$ (seconds)')
ax.set_xticks(range(1,7));ax.grid(axis='y',alpha=.16);ax.legend(loc='upper right',frameon=False,fontsize=9)
fig.savefig(out/'conversion-mismatch.pdf',bbox_inches='tight')
(out/'build').mkdir(exist_ok=True)
fig.savefig(out/'build'/'conversion-mismatch.png',dpi=160,bbox_inches='tight')
