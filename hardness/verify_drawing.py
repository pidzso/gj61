# Example 8.1: is the closed polygon whose i-th link lies on the i-th line of lines_and_points.json a straight-line sona drawing of the
# points in the file?  Reads only the cyclic list of lines and the points, and decides everything in exact arithmetic.
# usage: python verify_drawing.py [off|moved]   off: the four closed curves of the state OFF (one point in every bounded face)
#                                               moved: one point is moved into its neighbour's face (control, must end with FAIL)
import sys,json
from fractions import Fraction as F
from bisect import bisect_left
import numpy as np
from scipy.sparse import coo_matrix
from scipy.sparse.csgraph import connected_components
def refuse(t,v,tb):              # a condition that does not hold ends the program with FAIL
    print('condition not satisfied:' if t is AssertionError else 'error '+t.__name__+':',v); print('FAIL' if t is AssertionError else 'NO RESULT')
sys.excepthook=refuse
if not __debug__: sys.exit('NO RESULT: run without the option -O')
mode=sys.argv[1] if len(sys.argv)>1 else ''; assert mode in ('','off','moved')
o=json.load(open('lines_and_points.json')); pts=[(int(x),int(y)) for x,y in o['points']]
curves=o['off'] if mode=='off' else [o['lines']]; L=[];nxt=[];prv=[]
for c in curves:
    s=len(L); n=len(c); L+=[tuple(map(int,l)) for l in c]; nxt+=[s+(k+1)%n for k in range(n)]; prv+=[s+(k-1)%n for k in range(n)]
K=len(L)
if mode=='moved': pts[1]=(pts[0][0]+1,pts[0][1]); print('control: point 1 moved next to point 0')
if mode=='off': print('state OFF, the same lines as in the state ON:',sorted(L)==sorted(tuple(map(int,l)) for l in o['lines']))
assert len(set(pts))==len(pts)
def D(i,j): return L[i][0]*L[j][1]-L[j][0]*L[i][1]
def meet(i,j):
    d=D(i,j); x=L[i][2]*L[j][1]-L[j][2]*L[i][1]; y=L[i][0]*L[j][2]-L[j][0]*L[i][2]; return (x,y,d) if d>0 else (-x,-y,-d)
V=[meet(i,nxt[i]) for i in range(K)]          # end of link i; its start is V[prv[i]]
sgn=lambda v:(v>0)-(v<0)
SG=[[sgn(l[0]*v[0]+l[1]*v[1]-l[2]*v[2]) for l in L] for v in V]
assert all((SG[i][j]==0)==(j in (i,nxt[i])) for i in range(K) for j in range(K)),'a vertex lies on a third line'
seq=[];posn=[]                                # proper crossings along every link, strictly ordered
for i in range(K):
    a,b,c=L[i]; r=[]
    for j in range(K):
        if j!=i and SG[prv[i]][j]*SG[i][j]==-1 and SG[prv[j]][i]*SG[j][i]==-1: x,y,d=meet(i,j); r.append((F(-b*x+a*y,d),j))
    r.sort(); assert all(u[0]<v[0] for u,v in zip(r,r[1:])); seq.append(r); posn.append({j:k for k,(t,j) in enumerate(r)})
X=sum(map(len,seq))//2; off=[0]
for r in seq: off.append(off[-1]+len(r)+1)
f0=[];f1=[]
def corner(i,ei,j,ej): # the four quadrants at a common point; ei[s]: edge of i on side s of line j or None
    for si in (0,1):
        for sj in (0,1):
            u=ei[sj];v=ej[si]
            yield si,sj,u,v
for i in range(K):
    for k,(t,j) in enumerate(seq[i]):
        if j<i: continue
        d=D(i,j)>0; m=posn[j][i]; ei=(off[i]+k,off[i]+k+1) if d else (off[i]+k+1,off[i]+k); ej=(off[j]+m+1,off[j]+m) if d else (off[j]+m,off[j]+m+1)
        for si in (0,1):
            for sj in (0,1): f0.append(2*ei[sj]+si); f1.append(2*ej[si]+sj)
    j=nxt[i]; si=int(SG[nxt[i]][i]>0); sj=int(SG[prv[i]][j]>0)      # j's link lies on side si of i, i's link on side sj of j
    lo_i=D(i,j)>0; ei=off[i]+(len(seq[i]) if (sj==0)==lo_i else 0); ej=off[j]+(len(seq[j]) if (si==1)==lo_i else 0)
    f0+=[2*ei+si,2*ei+1-si]; f1+=[2*ej+sj,2*ej+1-sj]
E=off[-1]; assert E==2*X+K
nf,lab=connected_components(coo_matrix((np.ones(len(f0),np.int8),(f0,f1)),shape=(2*E,2*E)),directed=False)
print('closed curves',len(curves),'links',K,'proper crossings',X,'faces',nf,'points',len(pts)); assert nf==X+2
A=np.array([l[0] for l in L],object);B=np.array([l[1] for l in L],object);C=np.array([l[2] for l in L],object); Af=A.astype(float)
ylo=[];yhi=[]
for i in range(K):
    u,v=V[prv[i]],V[i]; a,b=F(u[1],u[2]),F(v[1],v[2]); ylo.append(min(a,b)); yhi.append(max(a,b))
yl=np.array([y.__floor__() for y in ylo],object); yh=np.array([y.__floor__() for y in yhi],object)  # for an integer p: p>y iff p>floor(y)
hts={}                                          # vertices at integer heights: a ray must not start at one of them or hit one first
for x,y,w in V:
    if y%w==0: hts.setdefault(y//w,[]).append(F(x,w))
cnt=np.zeros(nf,int); out=0; ties=0
for px,py in pts:
    sp=np.nonzero((yl<py)&(py<=yh))[0]; v=(A[sp]*px+B[sp]*py-C[sp]); assert all(x!=0 for x in v)
    d=-v.astype(float)/Af[sp]; g=np.nonzero(d>0)[0]
    if len(g)==0: out+=1; continue
    w=g[np.argsort(d[g])]
    if len(w)>1 and d[w[1]]<=d[w[0]]*(1+1e-9): ties+=1; w=sorted(g,key=lambda k:F(-v[k],A[sp[k]]))
    k=int(w[0]); j=int(sp[k]); a,b,c=L[j]; hx=F(c-b*py,a); s=-b*hx+a*py; assert not any(px<=x<=hx for x in hts.get(py,())); n=bisect_left(seq[j],(s,-1)); assert n==len(seq[j]) or seq[j][n][0]!=s
    cnt[lab[2*(off[j]+n)+(1 if v[k]>0 else 0)]]+=1
# the outside face: beyond the highest vertex
t=max(range(K),key=lambda i:F(V[i][1],V[i][2])); j=nxt[t]; si=int(SG[j][t]>0); sj=int(SG[prv[t]][j]>0); ei=off[t]+(len(seq[t]) if (sj==0)==(D(t,j)>0) else 0); outer=lab[2*ei+1-si]
inn=np.delete(cnt,outer); print('points that see no link',out,'| points in the outside face',int(cnt[outer]),'| bounded faces with 0,1,2,.. points',np.bincount(inn).tolist(),'| ties settled exactly',ties)
one=bool(out==0 and cnt[outer]==0 and (inn==1).all())
print('one point in every bounded face and none in the unbounded face:',one)
print('one closed polygon:',len(curves)==1,'| straight-line sona drawing of the points:',one and len(curves)==1)
ok=one and (len(curves)==4 and sorted(L)==sorted(tuple(map(int,l)) for l in o['lines']) if mode=='off' else len(curves)==1)
print('PASS' if ok else 'FAIL'); sys.exit(not ok)
