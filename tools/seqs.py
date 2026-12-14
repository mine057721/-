# usage: python3 seqs.py run_dir  -> per-step sequences
import sys, numpy as np
d=sys.argv[1]
lg=np.loadtxt(d+'/log.txt'); lg=lg[np.unique(lg[:,0],return_index=True)[1]]
L=open(d+'/segs.txt').read().split('\n'); n=int(L[0].split()[1])
A=np.array([[float(x) for x in l.split()[:4]] for l in L[1:n+1]])
r=np.maximum(np.hypot(A[:,0],A[:,1]),np.hypot(A[:,2],A[:,3]))
step=lg[:,0].astype(int); add=lg[:,1].astype(int); best=lg[:,2].astype(int); tot=lg[:,3].astype(int)
R=np.array([r[:t].max() for t in tot])
np.savetxt(d+'/seqs.tsv',np.c_[step,best,add,tot,R],fmt=['%d','%d','%d','%d','%.6f'],delimiter='\t',header='step\tbest\tadded\ttotal\tRmax')
print('best :',' '.join(map(str,best)))
print('added:',' '.join(map(str,add)))
