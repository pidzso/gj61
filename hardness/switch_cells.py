# Lemma 5.1: all 10395 pairings of the twelve rays of the switch, in exact arithmetic.
# The cells of the arrangement of the twelve lines are united along the removed parts of the lines; a pairing is valid if there are
# twelve faces and the twelve far sectors lie in different faces.  For every pairing it is also tested whether the crossing graph is a tree.
# Ray e = { b_e + s*w_e : s >= s_cut }.
# usage: python switch_cells.py [moved]     moved: the base point b_10 is changed (control, must end with FAIL)
import sys
from fractions import Fraction as F
from math import atan2,pi
BASE=[(1,2),(-3,-3),(1,1),(4,-4),(2,-5),(1,5),(-1,4),(-2,-4),(-1,-6),(3,-3),(3,1),(2,3)]
OUT =[(1,4),(-6,-1),(-1,1),(-3,1),(-2,5),(-3,-5),(-3,-1),(1,2),(-5,-3),(-2,-1),(3,4),(2,-3)]
N=12
def crs(a,b): return a[0]*b[1]-a[1]*b[0]
def par(i,j):   # parameter on line i of its common point with line j
    w=(BASE[j][0]-BASE[i][0],BASE[j][1]-BASE[i][1]); return F(crs(w,OUT[j]),crs(OUT[i],OUT[j]))
def pairings(s):
    if not s: yield (); return
    for k in range(1,len(s)):
        for r in pairings(s[1:k]+s[k+1:]): yield ((s[0],s[k]),)+r
def pt(i,t): return (BASE[i][0]+t*OUT[i][0],BASE[i][1]+t*OUT[i][1])
def analyse():
    T=[[None if i==j else par(i,j) for j in range(N)] for i in range(N)]     # fails if two lines are parallel
    assert len({pt(i,T[i][j]) for i in range(N) for j in range(i)})==66      # no three lines through one point
    order=[sorted((j for j in range(N) if j!=i),key=lambda j:T[i][j]) for i in range(N)]
    pos=[{j:k for k,j in enumerate(o)} for o in order]
    side=lambda p,j: crs(OUT[j],(p[0]-BASE[j][0],p[1]-BASE[j][1]))
    cells={}; edges=[]            # edge k of line i lies between crossings k-1 and k
    for i in range(N):
        t=[T[i][j] for j in order[i]]
        for k,s in enumerate([t[0]-1]+[(a+b)/2 for a,b in zip(t,t[1:])]+[t[-1]+1]):
            sg=[side(pt(i,s),j) for j in range(N)]; assert all((x!=0)==(j!=i) for j,x in enumerate(sg))
            c=[cells.setdefault(tuple(z if j==i else x>0 for j,x in enumerate(sg)),len(cells)) for z in (True,False)]
            edges.append((i,k,c[0],c[1]))
    assert len(cells)==1+N+66
    sector=[next(e[2] for e in edges if e[0]==i and e[1]==N-1) for i in range(N)]   # left of the far part of ray i
    assert len(set(sector))==N
    valid=[]; tree=[]; sep=0; tot=0; crossings={}
    for M in pairings(tuple(range(N))):
        tot+=1; cut=[0]*N
        for a,b in M: cut[a]=pos[a][b]; cut[b]=pos[b][a]
        up=list(range(len(cells)))          # way 1: unite the cells of the arrangement over the removed edges
        def f(c):
            while up[c]!=c: up[c]=up[up[c]]; c=up[c]
            return c
        for i,k,a,b in edges:
            if k<=cut[i]: up[f(a)]=f(b)     # present: k > cut
        faces={f(c) for c in range(len(up))}; far={f(c) for c in sector}
        if len(far)==N: sep+=1
        if len(far)==N and len(faces)==N: valid.append(M)
        g=[[] for _ in M]; X=[]              # way 2: the crossing graph of the six wedges is a tree
        for x in range(6):
            for y in range(x):
                c=[(min(i,j),max(i,j)) for i in M[x] for j in M[y] if pos[i][j]>cut[i] and pos[j][i]>cut[j]]
                X+=c
                if c: g[x].append(y); g[y].append(x)
        assert len(faces)==7+len(X)
        seen={0}; st=[0]
        while st:
            for y in g[st.pop()]:
                if y not in seen: seen.add(y); st.append(y)
        if len(X)==5 and len(seen)==6: tree.append(M); crossings[M]=sorted(X)
    return tot,valid,tree,sep,crossings
if __name__=='__main__':
    if sys.argv[1:]==['moved']: BASE[10]=(-3,2); print('control: base point b_10 changed to',BASE[10])
    tot,valid,tree,sep,crossings=analyse()
    print('pairings',tot,'valid',len(valid)); [print('  ',v,'crossings of rays',crossings.get(v)) for v in valid]
    print('the crossing graph is a tree for exactly the valid pairings:',valid==tree)
    print('pairings with the twelve far sectors in different faces (further faces allowed)',sep)
    print('cyclic order of the rays far out',sorted(range(N),key=lambda e:atan2(OUT[e][1],OUT[e][0])%(2*pi)))
    OFF=[(0,2),(6,3),(1,10),(9,5),(4,8),(11,7)]; ON=[(0,3),(6,2),(1,5),(9,10),(4,7),(11,8)]
    s=lambda v:frozenset(map(frozenset,v)); ok={s(v) for v in valid}=={s(OFF),s(ON)}
    print('the valid pairings are OFF and ON:',ok)
    ok=ok and valid==tree and tot==10395; print('PASS' if ok else 'FAIL'); sys.exit(not ok)
