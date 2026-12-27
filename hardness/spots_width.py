# The position of the 480 spots of Example 8.1, with integers and fractions only: a lower bound for |det(1,x,y)| over all triples of
# spots that are not on a common line, hence for the width of their triangles; the distances of the spots of one line; the distance of
# the two points of a pair from their spot.
# usage: python spots_width.py [planted]     planted: one spot is replaced by the midpoint of two others (control, must end with FAIL)
import json, math, sys
from fractions import Fraction as F
import numpy as np
o = json.load(open('lines_and_points.json')); U = int(o['unit'])
L = [tuple(map(int, l)) for l in o['lines']]; S = [tuple(map(int, p)) for p in o['points']]; K = len(L)
SP = []; own = []; near = []
for m in range(480):                                   # spot: common point of the segment x+ x- with the only line that separates them
    p, r = S[2*m], S[2*m+1]
    k = [i for i, (a, b, c) in enumerate(L) if (a*p[0]+b*p[1]-c)*(a*r[0]+b*r[1]-c) < 0]; assert len(k) == 1; k = k[0]
    a, b, c = L[k]; vp = a*p[0]+b*p[1]-c; vr = a*r[0]+b*r[1]-c; w = vp-vr
    x = (F(vp*r[0]-vr*p[0], w*U), F(vp*r[1]-vr*p[1], w*U)); SP.append(x); own.append(k)
    near += [(F(y[0], U)-x[0])**2+(F(y[1], U)-x[1])**2 for y in (p, r)]
assert all(own.count(k) == 3 for k in range(K))
if sys.argv[1:] == ['planted']:
    SP[300] = ((SP[0][0]+SP[200][0])/2, (SP[0][1]+SP[200][1])/2); print('control: spot 300 replaced by the midpoint of spots 0 and 200')
R = max(abs(v) for x in SP for v in x); G = 2**24      # coordinates are rounded to multiples of 1/G, error at most 1/(2G)
assert R < 27
D = 54                                                 # bound for the coordinates of differences
# error of the determinant: differences change by at most 1/G each, so |det - det'| <= 4*D/G + 2/G^2
ERR = F(4*D, G)+F(2, G*G); LOW = F(1, 10**5); T = math.ceil((LOW+ERR)*G*G)
assert 2*(D*G+2)**2 < 2**63                            # no overflow
def det(x, y, z): return (y[0]-x[0])*(z[1]-x[1])-(y[1]-x[1])*(z[0]-x[0])
n = len(SP); I = np.array([[math.floor(v*G+F(1, 2)) for v in x] for x in SP], np.int64); zero = []; redone = 0; low = None; trip = 0
for a in range(n-2):                                   # a rounded determinant above T settles the triple, the others are redone as fractions
    d = I[a+1:]-I[a]; M = np.abs(d[:, None, 0]*d[None, :, 1]-d[:, None, 1]*d[None, :, 0]); q = len(d); trip += q*(q-1)//2
    for b, c in zip(*np.nonzero(M <= T)):
        if b < c:
            redone += 1; v = abs(det(SP[a], SP[a+1+b], SP[a+1+c]))
            if v == 0: zero.append((a, a+1+int(b), a+1+int(c)))
            elif low is None or v < low: low = v
one = [t for t in zero if own[t[0]] == own[t[1]] == own[t[2]]]
print('triples', trip, 'redone as fractions', redone, 'with determinant 0:', len(zero), 'of them on a common line', len(one))
if low is not None: print('smallest nonzero |det| among the redone %.6e' % float(low))
good = (low is None or low > LOW) and len(one) == len(zero) == K
print('every triple not on a common line has |det| > 1e-5:', good)
# a line within e of three points means that their triangle has width at most 2e; the width is at least |det| / longest side
wide = good and LOW**2 > F(1, 10**14)*2*D*D
print('every triangle of three spots not on a common line has width > 1e-7:', wide)
far = min((SP[a][0]-SP[b][0])**2+(SP[a][1]-SP[b][1])**2 for a in range(480) for b in range(a) if own[a] == own[b]) > F(1, 625)
print('two spots on the same line have distance > 1/25:', far)
pair = F(99, 10**42)**2 < min(near) and max(near) < F(101, 10**42)**2
print('the two points of a pair have distance between 0.99e-40 and 1.01e-40 from their spot:', pair)
ok = wide and far and pair; print('PASS' if ok else 'FAIL'); sys.exit(not ok)
