import sys, numpy as np
from scipy.spatial import cKDTree
m=int(sys.argv[2]) if len(sys.argv)>2 else 6
L=open(sys.argv[1]).read().split('\n'); n=int(L[0].split()[1])
A=np.array([[float(x) for x in l.split()[:4]] for l in L[1:n+1]])
def key(S):  # orientation-free: sort endpoints
    p=S[:,:2]; q=S[:,2:]; sw=(p[:,0]>q[:,0]+1e-12)|((abs(p[:,0]-q[:,0])<=1e-12)&(p[:,1]>q[:,1]))
    a=np.where(sw[:,None],q,p); b=np.where(sw[:,None],p,q); return np.hstack([a,b])
K=key(A); T=cKDTree(K)
worst=0; miss=0
for g in range(2*m):
    k=g%m; th=2*np.pi*k/m; c,s=np.cos(th),np.sin(th)
    def f(P):
        x=c*P[:,0]-s*P[:,1]; y=s*P[:,0]+c*P[:,1]
        if g>=m: x=-x
        return np.stack([x,y],1)
    B=key(np.hstack([f(A[:,:2]),f(A[:,2:])])); d,_=T.query(B)
    worst=max(worst,d.max()); miss+=(d>1e-6).sum()
    if (d>1e-6).any(): print('g',g,'missing',(d>1e-6).sum(),'first idx',np.where(d>1e-6)[0][:5], 'dist',d.max())
print('segments',n,'missing images',miss,'worst',worst)
