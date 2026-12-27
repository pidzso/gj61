# Lemma 5.1: all pairings of the twelve rays of the switch, by tracing the faces of the union of the six wedges along their borders, closed
# off by a large circle, in exact arithmetic.  A pairing is valid if every face inside the circle has exactly one arc of the circle.
# usage: python switch_faces.py [moved]     moved: the base point b_10 is changed (control, must end with FAIL)
import sys
from fractions import Fraction as F
from functools import cmp_to_key

B = [(1,2),(-3,-3),(1,1),(4,-4),(2,-5),(1,5),(-1,4),(-2,-4),(-1,-6),(3,-3),(3,1),(2,3)]
W = [(1,4),(-6,-1),(-1,1),(-3,1),(-2,5),(-3,-5),(-3,-1),(1,2),(-5,-3),(-2,-1),(3,4),(2,-3)]

def cross(u, v): return u[0]*v[1]-u[1]*v[0]

def half(u): return 0 if (u[1] > 0 or (u[1] == 0 and u[0] > 0)) else 1
def angcmp(u, v):
    if half(u) != half(v): return half(u)-half(v)
    c = cross(u, v)
    return -1 if c > 0 else (1 if c < 0 else 0)

def pairings(els):
    if not els:
        yield []
        return
    a = els[0]
    for k in range(1, len(els)):
        for rest in pairings(els[1:k]+els[k+1:]):
            yield [(a, els[k])]+rest

def prepare(base, dirs):
    n = len(base)
    s = [[None]*n for _ in range(n)]      # s[i][j]: parameter on ray i of the crossing with line j
    for i in range(n):
        for j in range(n):
            if i == j: continue
            den = cross(dirs[i], dirs[j])
            assert den != 0, "parallel"
            d = (base[j][0]-base[i][0], base[j][1]-base[i][1])
            s[i][j] = F(cross(d, dirs[j]))/den
        assert len(set(x for x in s[i] if x is not None)) == n-1, "three concurrent"
    order = sorted(range(n), key=cmp_to_key(lambda a, b: angcmp(dirs[a], dirs[b])))  # ccw at infinity
    return s, order

def faces(pairing, s, order, dirs):
    """all faces inside the circle; returns list of numbers of circle arcs per face"""
    n = len(dirs)
    cut = [None]*n
    for a, b in pairing:
        cut[a] = s[a][b]; cut[b] = s[b][a]
    # nodes: ('x',i,j) i<j crossing or vertex; ('c',e) end of ray e on the circle
    nbr = {}     # node -> list of (direction vector, neighbour)
    def add(u, d, v): nbr.setdefault(u, []).append((d, v))
    for i in range(n):
        ev = []
        for j in range(n):
            if j == i: continue
            if s[i][j] >= cut[i] and s[j][i] >= cut[j]:
                ev.append((s[i][j], ('x', min(i, j), max(i, j))))
        ev.sort()
        seq = [e[1] for e in ev]+[('c', i)]
        d = dirs[i]; m = (-d[0], -d[1])
        for u, v in zip(seq, seq[1:]):
            add(u, d, v); add(v, m, u)
    # rotation system: next half-edge with the face on the left = clockwise next after the twin
    nxt = {}
    for u, L in nbr.items():
        if u[0] == 'x':
            L.sort(key=cmp_to_key(lambda a, b: angcmp(a[0], b[0])))
            m = len(L)
            for k in range(m):
                # arriving from L[k][1] into u; leave by the next one clockwise from the direction back
                nxt[(L[k][1], u)] = (u, L[(k-1) % m][1])
    pos = {e: k for k, e in enumerate(order)}
    for e in order:                       # circle, inside faces, counterclockwise on the circle
        c = ('c', e); inner = nbr[c][0][1]
        cn = ('c', order[(pos[e]+1) % n])
        nxt[(inner, c)] = (c, cn)         # face on the left of the outgoing ray: go ccw along the circle
        nxt[(c, cn)] = (cn, nbr[cn][0][1])
    seen = set(); out = []
    for h in nxt:
        if h in seen: continue
        k = 0; g = h
        while g not in seen:
            seen.add(g)
            if g[0][0] == 'c' and g[1][0] == 'c': k += 1
            g = nxt[g]
        assert g == h
        out.append(k)
    return out

def run(base, dirs):
    s, order = prepare(base, dirs)
    valid = []; sep = 0; tot = 0
    for p in pairings(list(range(len(base)))):
        tot += 1
        f = faces(p, s, order, dirs)
        assert sum(f) == len(base)
        if all(k == 1 for k in f): valid.append(p)
        if max(f) == 1: sep += 1
    return tot, valid, sep, order

if __name__ == '__main__':
    if sys.argv[1:] == ['moved']: B[10] = (-3, 2); print("control: base point b_10 changed to", B[10])
    tot, valid, sep, order = run(B, W)
    print("pairings", tot, "valid", len(valid))
    for v in valid: print("  ", v)
    print("pairings with the twelve far sectors in different faces (further faces allowed)", sep)
    print("cyclic order of the rays far out", order)
    OFF = [(0,2),(6,3),(1,10),(9,5),(4,8),(11,7)]; ON = [(0,3),(6,2),(1,5),(9,10),(4,7),(11,8)]
    s = lambda v: frozenset(map(frozenset, v)); ok = {s(v) for v in valid} == {s(OFF), s(ON)} and tot == 10395
    print("the valid pairings are OFF and ON:", ok)
    print("PASS" if ok else "FAIL"); sys.exit(not ok)
