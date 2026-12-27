# (H5) of Example 8.1: any three collinear spots lie on a common line.  A spot is given by homogeneous integer coordinates; the
# determinant of every triple of spots is computed modulo two primes.  A determinant that is not 0 modulo one of them is not 0.
# usage: python spots_modular.py [planted]     planted: one spot is replaced by the midpoint of two others (control, must end with FAIL)
import json, math, sys
import numpy as np
o = json.load(open('lines_and_points.json'))
L = [tuple(map(int, l)) for l in o['lines']]; S = [tuple(map(int, p)) for p in o['points']]; K = len(L)
SP = []; own = []                      # points 2m and 2m+1 are the pair at spot m, on the two sides of exactly one line
for m in range(480):
    p, u = S[2*m], S[2*m+1]; k = [i for i, (a, b, c) in enumerate(L) if (a*p[0]+b*p[1]-c)*(a*u[0]+b*u[1]-c) < 0]; assert len(k) == 1; k = k[0]
    a, b, c = L[k]; vp = a*p[0]+b*p[1]-c; vr = a*u[0]+b*u[1]-c; w = vp-vr
    SP.append((vp*u[0]-vr*p[0], vp*u[1]-vr*p[1], w)); own.append(k)
assert all(own.count(k) == 3 for k in range(K))
if sys.argv[1:] == ['planted']:
    p, u = SP[0], SP[200]; SP[300] = (p[0]*u[2]+u[0]*p[2], p[1]*u[2]+u[1]*p[2], 2*p[2]*u[2]); print('control: spot 300 replaced by the midpoint of spots 0 and 200')
def zero_mod(P):                       # triples whose determinant is 0 modulo P; every product stays below 2^62
    X = np.array([[x % P for x in s] for s in SP], np.int64); z = set(); n = len(SP); triples = 0
    for a in range(n):
        u = np.stack([(X[a, 1]*X[:, 2]-X[a, 2]*X[:, 1]) % P, (X[a, 2]*X[:, 0]-X[a, 0]*X[:, 2]) % P, (X[a, 0]*X[:, 1]-X[a, 1]*X[:, 0]) % P], 1)
        det = np.zeros((n, n), np.int64); triples += (n-1-a)*(n-2-a)//2
        for c in range(3): det = (det+np.outer(u[:, c], X[:, c]) % P) % P
        for b, c in zip(*np.nonzero(det == 0)):
            if a < b < c: z.add((a, int(b), int(c)))
    return z, triples
P1, P2 = 2147483647, 2147483629
print('primes', P1, P2, all(p % d for p in (P1, P2) for d in range(2, math.isqrt(p)+1)))
z1, triples = zero_mod(P1); z2, _ = zero_mod(P2); Z = z1 & z2
one = {t for t in Z if own[t[0]] == own[t[1]] == own[t[2]]}
print('spots', len(SP), 'triples', triples, 'with determinant 0 modulo both primes', len(Z), 'of them on a common line', len(one))
print('triples not on a common line that remain', sorted(Z-one))
ok = Z == one and len(one) == K; print('(H5):', ok); print('PASS' if ok else 'FAIL'); sys.exit(not ok)
