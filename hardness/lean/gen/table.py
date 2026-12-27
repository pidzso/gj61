# python <this folder>/gen/table.py, from the project root: computes from the twelve rays, in exact arithmetic, the number farTable,
# the codes of the two pairings and the spanning trees of Switch.lean, checks them, and prints them.
from fractions import Fraction as F
B=[(1,2),(-3,-3),(1,1),(4,-4),(2,-5),(1,5),(-1,4),(-2,-4),(-1,-6),(3,-3),(3,1),(2,3)]
W=[(1,4),(-6,-1),(-1,1),(-3,1),(-2,5),(-3,-5),(-3,-1),(1,2),(-5,-3),(-2,-1),(3,4),(2,-3)]
cr=lambda a,b:a[0]*b[1]-a[1]*b[0]
par=lambda i,j: F(cr((B[j][0]-B[i][0],B[j][1]-B[i][1]),W[j]),cr(W[i],W[j]))
P=[[None if i==j else par(i,j) for j in range(12)] for i in range(12)]
for i in range(12):
    for j in range(12):
        assert i==j or all(B[i][k]+P[i][j]*W[i][k]==B[j][k]+P[j][i]*W[j][k] for k in (0,1))
    assert len(set(P[i]))==12                      # no three lines through one point
T=sum(1<<(256*i+16*a+j) for i in range(12) for a in range(12) for j in range(12) if i not in (a,j) and P[i][a]<P[i][j])
print("farTable :=",hex(T))
for name,M in (("off",[(0,2),(6,3),(1,10),(9,5),(4,8),(11,7)]),("on",[(0,3),(6,2),(1,5),(9,10),(4,7),(11,8)])):
    f=[None]*12
    for a,b in M: f[a]=b; f[b]=a
    X=[(i,j) for i in range(12) for j in range(i+1,12) if f[i]!=j and P[i][f[i]]<P[i][j] and P[j][f[j]]<P[j][i]]
    up=[0]*12; d=[0]+[None]*11; q=[0]
    for v in q:
        for w in range(12):
            if d[w] is None and (f[v]==w or (min(v,w),max(v,w)) in X): d[w]=d[v]+1; up[w]=v; q.append(w)
    assert len(q)==12 and len(X)==5
    print(name,"partners",f,"code",hex(sum(f[i]<<4*i for i in range(12))),"crossings",X,"parent",up,"depth",d)
