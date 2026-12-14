# usage: python3 draw.py segs.txt out.png [title]
import sys, numpy as np, matplotlib
matplotlib.use('Agg'); import matplotlib.pyplot as plt
from matplotlib.collections import LineCollection
L=open(sys.argv[1]).read().split('\n'); step,n=map(int,L[0].split())
A=np.array([[float(x) for x in l.split()[:4]] for l in L[1:n+1]])
fig,ax=plt.subplots(figsize=(9,9),dpi=150)
idx=np.arange(n)/max(n-1,1)
lc=LineCollection(A.reshape(-1,2,2),linewidths=0.35,colors=plt.cm.viridis(idx)); ax.add_collection(lc)
r=np.abs(A).max()*1.03; ax.set_xlim(-r,r); ax.set_ylim(-r,r); ax.set_aspect('equal'); ax.axis('off')
ax.set_title((sys.argv[3]+'  ' if len(sys.argv)>3 else '')+f'{step} steps, {n} segments (color = order added)',fontsize=11)
fig.tight_layout(); fig.savefig(sys.argv[2])
