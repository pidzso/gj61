# Constructs the lines and points of Example 8.1 (one triple, 141 frame lines, 160 lines, 10708 points) from the starting positions in
# layout.json, and checks general position, the type of the switch and the conditions (H1)-(H4) of Section 4.
# All decisions are made with integers or fractions; floats only choose candidates and sort before an exact test.
# If lines_and_points.json exists, the result is compared with it; otherwise the result is written to it.
# usage: python build_points.py [q]     q: odd number of frame lines, default 141; q = 131 is a control and must end with FAIL
import sys,json,math,random,os
from fractions import Fraction as F
import numpy as np
from scipy.sparse import coo_matrix
from scipy.sparse.csgraph import connected_components
import switch_cells as gad
def refuse(t,v,tb):              # a condition that does not hold ends the program with FAIL
    print('condition not satisfied:' if t is AssertionError else 'error '+t.__name__+':',v); print('FAIL' if t is AssertionError else 'NO RESULT')
sys.excepthook=refuse
if not __debug__: sys.exit('NO RESULT: run without the option -O')
q=int(sys.argv[1]) if len(sys.argv)>1 else 141; h=(q-1)//2; assert q%2==1
lay=json.load(open('layout.json')); rnd=random.Random(5); npr=np.random.default_rng(5)
U=10**9
def say(*a): print(*a,flush=True)
OFF=[(0,2),(6,3),(1,10),(9,5),(4,8),(11,7)]; ON=[(0,3),(6,2),(1,5),(9,10),(4,7),(11,8)]
CONN=[(2,1),(10,4),(8,0),(3,6),(5,9),(7,11)]; cut=lay['Cut']
# ---------- lines a x + b y = c (coordinates in units 1/U)
L=[]
def add(a,b,c): L.append((int(a),int(b),int(c))); return len(L)-1
ang=[2*math.pi*i/q for i in range(q)]
for i in range(q): add(round(U*math.cos(ang[i])),round(U*math.sin(ang[i])),U*U+(rnd.randint(-999*U,999*U) if i else 0))   # the shifts break the symmetry
nrm=np.array([[math.cos(t),math.sin(t)] for t in ang]); mesh=[i for i in range(q) if i not in (0,h)]
def clear(X,skip=()): idx=[i for i in range(q) if i not in skip]; return np.abs(X@nrm[idx].T-1).min(1)
def near(p,w,d=None):        # a point near p far from all frame lines
    X=p+(npr.uniform(-1,1,(3000,2))*w if d is None else npr.uniform(-1,1,(3000,1))*w*np.array(d))
    return X[np.argmax(clear(X,() if d is None else (0,h)))]
def width(p): r=np.hypot(*p); return 1.0*math.pi*r*max(1,math.sqrt(max(r*r-1,0)))/q
P=[np.array(p) for p in lay['P']]; Z=[near(P[0],width(P[0]))]
for k in range(1,13):        # turn points: moved more along the ray than across it, to keep the type of the switch
    d=P[k]-P[0]; l=np.hypot(*d); d=d/l; w=width(P[k]); X=Z[0]+l*d+npr.uniform(-1,1,(3000,1))*w*d+npr.uniform(-1,1,(3000,1))*min(w,.03*l)*np.array((-d[1],d[0])); Z.append(X[np.argmax(clear(X))])
a=near(P[13],width(P[13]),(0,1.)); B0=lay['B']; tb=np.array([nrm[h][1],-nrm[h][0]]); b=near(nrm[h]+B0*tb,width(P[14]),tb)
I=lambda p:(round(p[0]*U),round(p[1]*U)); z=I(Z[0]); T=[I(p) for p in Z[1:]]
m=lay['M']; mb=[(m[0]*x+m[1]*y,m[2]*x+m[3]*y) for x,y in gad.BASE]
X66=[gad.pt(i,gad.par(i,j)) for i in range(12) for j in range(i)]; rad=max(math.hypot(m[0]*float(x)+m[1]*float(y),m[2]*float(x)+m[3]*float(y)) for x,y in X66)
sig=.35*clear(Z[0][None])[0]*U/rad
def join(p,r): return add(p[1]-r[1],r[0]-p[0],(p[1]-r[1])*p[0]+(r[0]-p[0])*p[1])
G=[join(T[e],(z[0]+round(sig*mb[e][0]),z[1]+round(sig*mb[e][1]))) for e in range(12)]
zone={'z':list(G)}; con={}; name={}
AA=I(a); AA=(U,AA[1]); BB=I(b)
for k,(o,n) in enumerate(CONN):
    if k==cut: x=join(T[o],AA); y=join(BB,T[n]); con[o]=x; con[n]=y; zone['A']=[0,x]; zone['B']=[h,y]; cA,cB=x,y
    else: con[o]=con[n]=join(T[o],T[n])
for e in range(12): zone['P%d'%e]=[G[e],con[e]]
K=len(L); assert K==q+19; say('frame lines',q,'gadget lines',len(G),'connectors',len(set(con.values())),'lines K',K)
inner=[0,h]+list(range(q,K)); innset=set(inner)
# ---------- the arrangement: order of the crossings on every line, direction (-b,a)
D=[[L[i][0]*L[j][1]-L[j][0]*L[i][1] for j in range(K)] for i in range(K)]
order=[];rank=np.full((K,K),-1,np.int64);val=[]
for i in range(K):
    ai,bi,ci=L[i]; nn=ai*ai+bi*bi; r=[]
    for j in range(K):
        if j==i: continue
        d=D[i][j]; assert d!=0; s=L[j][2]*nn-ci*(ai*L[j][0]+bi*L[j][1]);
        if d<0: s,d=-s,-d
        r.append((s/d,s,d,j))
    r.sort()
    assert all(x[1]*y[2]<y[1]*x[2] for x,y in zip(r,r[1:]))
    order.append([x[3] for x in r]); val.append([x[0]/nn for x in r])
    for k,x in enumerate(r): rank[i,x[3]]=k
rk=rank.tolist(); say('general position: no two lines parallel, no three through one point')
def cross(i,j): d=D[i][j]; return F(L[i][2]*L[j][1]-L[j][2]*L[i][1],d),F(L[i][0]*L[j][2]-L[j][0]*L[i][2],d)
# edge k of line i lies between crossings k-1 and k; node 2*(i*K+k)+side, side 1: a x+b y>c
E=lambda i,k:i*K+k
f0=[];f1=[]
for i in range(K):
    for j in range(i):
        d=D[i][j]>0; r,s=rk[i][j],rk[j][i]
        for si in (0,1):
            for sj in (0,1): f0.append(2*E(i,r+(1 if (sj==1)==d else 0))+si); f1.append(2*E(j,s+(1 if (si==1)==(not d) else 0))+sj)
NN=2*K*K
def comp(n,u,v): return connected_components(coo_matrix((np.ones(len(u),np.int8),(u,v)),shape=(n,n)),directed=False)
nc,cell=comp(NN,f0,f1); assert nc==1+K+K*(K-1)//2
lc=cell[0::2];rc=cell[1::2]      # the two cells at every edge
def faces(present):              # components of the complement of a set of edges, as labels of the cells
    ab=np.ones(K*K,bool); ab[list(present)]=False; ab=np.nonzero(ab)[0]; return comp(nc,lc[ab],rc[ab])
outcells={int(c) for i in range(K) for k in (0,K-1) for c in (lc[E(i,k)],rc[E(i,k)])}
# ---------- H1: star type of the frame
for i in range(q): assert [j for j in order[i] if j<q]==[(i+t)%q for t in list(range(-h,0))+list(range(1,h+1))]
assert all((D[i][j]>0)==((j-i)%q<=h) for i in range(q) for j in range(q) if i!=j); say('H1 the frame lines have the star type: ok')
def seg(i,x,y): r,s=sorted((rk[i][x],rk[i][y])); return [E(i,k) for k in range(r+1,s+1)]
M=[e for i in mesh for e in seg(i,(i-h)%q,(i+h)%q)]+seg(0,h+1,q-1)+seg(h,h+1,2*h)
nm,mf=faces(M); mouter={int(mf[c]) for c in outcells}; assert len(mouter)==1; mouter=mouter.pop(); say('bounded faces of the mesh',nm-1)
Mset=set(M)
def template(pairs):
    t=[]; end={}
    for x,y in pairs: end[G[x]]=G[y]; end[G[y]]=G[x]
    t+=[e for i in mesh for e in seg(i,(i-h)%q,(i+h)%q)]+seg(0,h+1,cA)+seg(h,2*h,cB)
    for e in range(12): t+=seg(G[e],con[e],end[G[e]])
    for k,(o,n) in enumerate(CONN):
        if k!=cut: t+=seg(con[o],G[o],G[n])
    t+=seg(cA,G[CONN[cut][0]],0)+seg(cB,G[CONN[cut][1]],h); return t,end
tpl={'OFF':template(OFF)[0],'ON':template(ON)[0]}
# ---------- H2: zones
def around(i,j): # the M-faces at the crossing of i and j
    r=rk[i][j]; return {int(mf[c]) for k in (r,r+1) for c in (lc[E(i,k)],rc[E(i,k)])}
Gz={}
for w,ls in zone.items():
    s=set().union(*(around(i,j) for i in ls for j in ls if i<j)); assert len(s)==1 and mouter not in s,('zone not in one face',w); Gz[w]=s.pop()
assert len(set(Gz.values()))==len(zone)==15; zf={v:k for k,v in Gz.items()}
tau=(set(tpl['OFF'])|set(tpl['ON']))-Mset; Tout=[]; hit={}
for e in tau:
    i=e//K; f=int(mf[lc[e]]); assert f==int(mf[rc[e]])!=mouter; hit.setdefault(f,set()).add(i)
    if f not in zf: Tout.append(e)
for w,ls in zone.items(): assert hit[Gz[w]]==set(ls),('zone met by others',w)
# the twelve gadget lines have the type of the lines of Section 5: same order of the crossings on every ray (this decides which pairings are valid)
for e in range(12):
    i=G[e]; o=[G.index(j) for j in order[i] if j in G]; o=o[::-1] if rk[i][con[e]]>rk[i][G[(e+1)%12]] else o    # from the turn point inwards
    assert o==sorted((f for f in range(12) if f!=e),key=lambda f:-gad.par(e,f)),('type of the switch',e)
say('the switch has the type of the twelve lines of Section 5: ok')
say('H2 the 15 zones are different bounded faces and are met only by their own links: ok')
# ---------- H3: no overshoot
need={j:[K,-1] for j in mesh}; bord={}
for e in M:
    for c in (lc[e],rc[e]): bord.setdefault(int(mf[c]),[]).append(e)
def use(j,r): need[j][0]=min(need[j][0],r); need[j][1]=max(need[j][1],r)
nshot=0
for w,ls in zone.items():
    for i in ls:
        inz=sorted(k for k in range(K) if int(mf[lc[E(i,k)]])==Gz[w] and E(i,k) not in Mset); assert inz==list(range(inz[0],inz[-1]+1))
        tk=[e%K for e in Tout if e//K==i]; d=1 if min(tk)<inz[0] else -1; assert (max(tk)<inz[0]) if d==1 else (min(tk)>inz[-1])
        k=inz[-1] if d==1 else inz[0]; ok=False
        cr=[order[i][r] for r in range(inz[0],inz[-1])]; assert all(c in ls for c in cr if c in innset),('foreign line in zone',w)
        while True:
            c=order[i][k if d==1 else k-1]     # crossing that ends edge k in direction d
            if c not in need or not rk[c][(c-h)%q]<rk[c][i]<rk[c][(c+h)%q]: break
            use(c,rk[c][i]); k+=d; f=int(mf[lc[E(i,k)]])
            if ok: break
            if f==mouter: break
            if f not in zf and f not in hit and all(e//K in need for e in bord[f]):
                c=order[i][k if d==1 else k-1]
                if c in need: use(c,rk[c][i]); [use(e//K,x) for e in bord[f] for x in (e%K-1,e%K)]; ok=True; break
        assert ok,('overshoot not blocked',w,i); nshot+=1
say('H3 all',nshot,'overshoots are blocked by an empty mesh face: ok')
# ---------- H4: spots
nr,reg=faces(set(M)|set(Tout)); router=int(reg[next(iter(outcells))])
used=set(); spots=[]
zcell=lambda c:int(mf[c]) in zf
def free(e):
    a,b=int(reg[lc[e]]),int(reg[rc[e]]); return a!=b and router not in (a,b) and not zcell(lc[e]) and not zcell(rc[e]) and a not in used and b not in used
def take(i,ks):
    ks=[k for k in ks if free(E(i,k))]
    if not ks: return False
    k=max(ks,key=lambda k:val[i][k]-val[i][k-1]); e=E(i,k); used.update((int(reg[lc[e]]),int(reg[rc[e]]))); spots.append((i,k)); return True
Tin={}
for e in Tout: Tin.setdefault(e//K,[]).append(e%K)
for i in inner:
    ks=[k for k in Tin[i] if hit[int(mf[lc[E(i,k)]])]=={i}]
    for _ in range(3): assert take(i,ks),('inner spots',i)
def between(i,x,y): r,s=rk[i][x%q],rk[i][y%q]; return range(r+1,s+1)
late=[]
for i in mesh:
    lo,hi=need[i]
    for tag,ks in (('+',between(i,i+h-2,i+h-1)),('+',between(i,i+h-4,i+h-3)),('-',between(i,i-h+5,i-h+6))):
        ks=[k for k in ks if (k>hi if tag=='+' else k<=lo)]
        if not take(i,ks): late.append((i,tag))
for i,tag in late:
    lo,hi=need[i]; t0,t1=rk[i][(i-h)%q],rk[i][(i+h)%q]; ks=[k for k in range(t0+1,t1+1) if (k>hi if tag=='+' else k<=lo)]; assert take(i,ks),('mesh spot',i,tag)
by={i:sorted(k for j,k in spots if j==i) for i in range(K)}; assert all(len(v)==3 for v in by.values()) and len(used)==6*K
assert all(by[j][0]<=need[j][0] and need[j][1]<by[j][-1] for j in mesh)
say('H4 three spots on each of the',K,'lines,',6*K,'different regions; re-chosen spots',len(late),': ok')
# ---------- H2, last sentence: tips
for a in range(1,q):
    i,j=a,(a+h)%q; e=E(i,rk[i][j]); fs={int(mf[lc[e]]),int(mf[rc[e]])}; assert mouter in fs; f=(fs-{mouter}).pop(); assert f not in zf and f not in hit
    e=E(j,rk[j][i]+1); assert {int(mf[lc[e]]),int(mf[rc[e]])}=={f,mouter}
say('H2 (tips) the faces at the',q-1,'tips are free of inner links: ok')
# ---------- the point set
def vert(i,k): return cross(i,order[i][k])        # crossing number k of line i
SC=10**60                                        # points are integers in units 1/(U*SC)
S=[]
DEL=F(1,10**40)
for i,k in spots:
    p,r=vert(i,k-1),vert(i,k); t=F(rnd.randint(3000,7000),10000); s=(p[0]+t*(r[0]-p[0]),p[1]+t*(r[1]-p[1]))
    n=math.hypot(L[i][0],L[i][1]); u=(F(L[i][0]/n),F(L[i][1]/n))
    for g in (1,-1): S.append(tuple(round((s[c]+g*DEL*U*u[c])*SC) for c in (0,1)))
corner={}
for i in range(K):
    for k in range(1,K-1):
        for c in (lc[E(i,k)],rc[E(i,k)]): corner.setdefault(int(c),[]).append((i,k))
FV={}
def fv(i,k):
    if (i,k) not in FV: x=vert(i,k); FV[i,k]=(float(x[0])/U,float(x[1])/U)
    return FV[i,k]
def tri(c):                                      # largest triangle on three corners of a bounded cell
    v={}
    for i,k in corner[c]:
        for t in (k-1,k): v[frozenset((i,order[i][t]))]=(i,t)
    v=list(v.values()); p0=v[0]; x0=fv(*p0); p1=max(v,key=lambda w:math.dist(x0,fv(*w))); x1=fv(*p1)
    ar=lambda w:abs((x1[0]-x0[0])*(fv(*w)[1]-x0[1])-(x1[1]-x0[1])*(fv(*w)[0]-x0[0])); p2=max(v,key=ar); return ar(p2),(p0,p1,p2)
def put(c):
    w=[vert(*x) for x in tri(c)[1]]; S.append(tuple(round(sum(x[t] for x in w)/3*SC) for t in (0,1)))
cells={}
for c in range(nc):
    if c in outcells: continue
    f=int(mf[c])
    if f in zf or f==mouter: continue
    r=int(reg[c])
    if r not in used: cells.setdefault(r,[]).append(c)
for r,cs in cells.items():
    cs=[c for c in cs if c in corner]; put(max(cs,key=lambda c:tri(c)[0]) if len(cs)>1 else cs[0])
n1=len(S); tset={k:set(v) for k,v in tpl.items()}; ntf={}
for k in tpl: ntf[k]=faces(tset[k])
for w,g in Gz.items():
    if w=='z':     # one point in each of the 12 far sectors: the cell left of ray e where it enters the zone
        for e in range(12):
            i=G[e]; ks=[x%K for x in tau if x//K==i and int(mf[lc[x]])==g]; tk=Tin[i]; k=max(ks) if min(tk)>max(ks) else min(ks); put(int(rc[E(i,k)]))
    else:
        d={}
        for c in range(nc):
            if int(mf[c])==g: d.setdefault(int(ntf['ON'][1][c]),[]).append(c)
        assert len(d)==2; [put(max(cs,key=lambda c:tri(c)[0])) for cs in d.values()]
say('points',len(S),'of them at spots',6*K,'in zones',len(S)-n1)
# ---------- both states: number of faces and curves (the points are checked by verify_drawing.py)
def cyc(pairs):
    end=template(pairs)[1]; nb={i:[(i-h)%q,(i+h)%q] for i in mesh}; nb[0]=[h+1,cA]; nb[h]=[2*h,cB]; nb[cA]=[0,G[CONN[cut][0]]]; nb[cB]=[h,G[CONN[cut][1]]]
    for e in range(12): nb[G[e]]=[con[e],end[G[e]]]
    for k,(o,n) in enumerate(CONN):
        if k!=cut: nb[con[o]]=[G[o],G[n]]
    left=set(nb); cs=[]
    while left:
        s=min(left); c=[s]; p,x=s,nb[s][0]
        while x!=s: c.append(x); y=nb[x][0] if nb[x][1]==p else nb[x][1]; p,x=x,y
        cs.append(c); left-=set(c)
    return cs
for k,pr in (('OFF',OFF),('ON',ON)): cs=cyc(pr); say('state',k,': closed curves',len(cs),'bounded faces',ntf[k][0]-1)
cy=cyc(ON)[0]; assert len(cy)==K
obj=dict(unit=str(U*SC),lines=[[str(v) for v in (L[i][0],L[i][1],L[i][2]*SC)] for i in cy],points=[[str(x),str(y)] for x,y in S],off=[[ [str(v) for v in (L[i][0],L[i][1],L[i][2]*SC)] for i in c] for c in cyc(OFF)])
name='lines_and_points.json'
if os.path.exists(name): ok=json.load(open(name))==obj; say('the same lines and points as in '+name+':',ok)
else: ok=q==141; json.dump(obj,open(name,'w')) if ok else None; say('written to '+name+':',ok)
say('PASS' if ok else 'FAIL'); sys.exit(not ok)
