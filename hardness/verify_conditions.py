# Example 8.1, checked from lines_and_points.json alone, in exact arithmetic: (1) the polygon is a straight-line sona drawing of the points,
# (2) the conditions (H1)-(H4) of Section 4 hold, (3) the pairs at the spots are close enough for Lemma 2.1 with r = 0 (together with
# spots_width.py), (4) exactly two pairings of the twelve gadget lines are valid.  The first 960 points are the pairs at the spots.
# usage: python verify_conditions.py [moved|shifted]     moved: one point is moved into another face; shifted: one line is shifted
#                                                        (controls, must end with FAIL)
import sys, json, bisect, math
from fractions import Fraction as F
import switch_faces as gad
def refuse(t,v,tb):              # a condition that does not hold ends the program with FAIL
    print('condition not satisfied:' if t is AssertionError else 'error '+t.__name__+':',v); print('FAIL' if t is AssertionError else 'NO RESULT')
sys.excepthook=refuse
if not __debug__: sys.exit('NO RESULT: run without the option -O')
mode = sys.argv[1] if len(sys.argv) > 1 else ""; assert mode in ("", "moved", "shifted")
def say(*a): print(*a, flush=True)

o = json.load(open("lines_and_points.json"))
U = int(o["unit"])
L = [tuple(int(v) for v in l) for l in o["lines"]]        # a X + b Y = c, X = U x
S = [tuple(int(v) for v in p) for p in o["points"]]
assert len(set(S)) == len(S)
if mode == "moved": S[5000] = (S[5000][0]+U//2, S[5000][1]); say("control: point 5000 moved by 1/2")
if mode == "shifted": L[150] = (L[150][0], L[150][1], L[150][2]+10**9*U//50); say("control: line 150 shifted by 1/50")
K = len(L); assert K == 160
say("K", K, "points", len(S))
L = [(a, b, c) if c > 0 else (-a, -b, -c) for a, b, c in L]    # outward normal, origin on the left of (-b,a)
D = [(-b, a) for a, b, c in L]

def meet(i, j):
    a, b, c = L[i]; a2, b2, c2 = L[j]
    w = a*b2-a2*b
    assert w != 0, "parallel"
    x = c*b2-c2*b; y = a*c2-a2*c
    return (x, y, w) if w > 0 else (-x, -y, -w)
PT = {}
for i in range(K):
    for j in range(i+1, K): PT[i, j] = meet(i, j)
def pt(i, j): return PT[(i, j) if i < j else (j, i)]
par = [[None]*K for _ in range(K)]
for i in range(K):
    for j in range(K):
        if i != j:
            x, y, w = pt(i, j); par[i][j] = F(D[i][0]*x+D[i][1]*y, w)
order = []
for i in range(K):
    js = sorted((j for j in range(K) if j != i), key=lambda j: par[i][j])
    assert len(set(par[i][j] for j in js)) == K-1, "three concurrent"
    order.append(js)
say("general position: ok (no two parallel, no three concurrent)")

# ---------- H1 -------------
q = 141; h = 70
frame = {}                         # lambda index -> link number
for k in range(q): frame[k*(h+1) % q] = k
assert len(frame) == q and frame[0] == 0 and frame[h] == q-1
lam = {k: i for i, k in frame.items()}
def cr(u, v): return u[0]*v[1]-u[1]*v[0]
for i in range(q):
    k = frame[i]
    seq = [lam[j] for j in order[k] if j < q]
    assert seq == [(i+d) % q for d in list(range(-h, 0))+list(range(1, h+1))], "H1 order"
    for d in range(1, h+1): assert cr(L[k][:2], L[frame[(i+d) % q]][:2]) > 0
    # tangent point (foot of the origin) lies between i-1 and i+1
    assert par[k][frame[(i-1) % q]] < 0 < par[k][frame[(i+1) % q]]
say("H1: ok; line 0 is x=1:", L[0][1] == 0 and L[0][2] == L[0][0]*U)

# ---------- segments and face tracing -------------
def trace(seg):
    """seg: dict line -> (lo,hi) parameters. returns face id of half-edges (line, pos, dir), nodes on the lines, #faces"""
    nodes = {}
    for i, (lo, hi) in seg.items():
        nodes[i] = [j for j in order[i] if j in seg and lo <= par[i][j] <= hi and seg[j][0] <= par[j][i] <= seg[j][1]]
        assert par[i][nodes[i][0]] == lo and par[i][nodes[i][-1]] == hi, "link end is no node"
    pos = {i: {j: p for p, j in enumerate(ns)} for i, ns in nodes.items()}
    face = {}; nf = 0
    # half-edge (i,p,+1): from node p to p+1 on line i ; (i,p,-1): from node p+1 to p
    def nxt(e):
        i, p, s = e
        j = nodes[i][p+1] if s > 0 else nodes[i][p]
        d = (D[i][0]*s, D[i][1]*s)
        pj = pos[j][i]; ns = nodes[j]
        cand = []
        if pj < len(ns)-1: cand.append((D[j], (j, pj, 1)))
        if pj > 0: cand.append(((-D[j][0], -D[j][1]), (j, pj-1, -1)))
        pi = p+1 if s > 0 else p
        st = None
        if s > 0 and pi < len(nodes[i])-1: st = (i, pi, 1)
        if s < 0 and pi > 0: st = (i, pi-1, -1)
        left = [e2 for v, e2 in cand if cr(d, v) > 0]
        if left: return left[0]
        if st: return st
        assert len(cand) == 1, "dangling"
        return cand[0][1]
    for i in seg:
        for p in range(len(nodes[i])-1):
            for s in (1, -1):
                e = (i, p, s)
                if e in face: continue
                g = e
                while g not in face:
                    face[g] = nf; g = nxt(g)
                assert g == e
                nf += 1
    return nodes, face, nf

def outer_face(seg, nodes, face):
    # topmost end of a link: a node where both lines end
    best = None
    for i, (lo, hi) in seg.items():
        for j, s in ((nodes[i][0], -1), (nodes[i][-1], 1)):
            x, y, w = pt(i, j); Y = F(y, w)
            if best is None or Y > best[0]: best = (Y, i, j, s)
    Y, i, j, s = best
    d = (D[i][0]*s, D[i][1]*s)                 # arriving on i at node j
    ns = nodes[j]; pj = ns.index(i); assert pj in (0, len(ns)-1), "topmost node is not a tip"
    s2 = 1 if pj == 0 else -1
    d2 = (D[j][0]*s2, D[j][1]*s2)
    ein = (i, len(nodes[i])-2 if s > 0 else 0, s)
    rev = (i, ein[1], -s)
    return face[rev] if cr(d, d2) > 0 else face[ein]

def locate(seg, nodes, face, P):
    """face id of a point by the vertical ray upwards; None = ray meets nothing"""
    X, Y = P; best = None
    for i in seg:
        a, b, c = L[i]
        if b == 0: continue
        # y on line i at X: (c - a X)/b
        num = c-a*X; den = b
        if den < 0: num, den = -num, -den
        if num <= Y*den:
            assert num != Y*den, "point on a line"
            continue
        if best is not None and num*best[1] >= best[0]*den: continue
        t = F(D[i][0]*X*den+D[i][1]*num, den)
        lo, hi = seg[i]
        if lo <= t <= hi: best = (num, den, i, t)
    if best is None: return None
    _, _, i, t = best
    prs = parl[id(nodes)][i]
    p = bisect.bisect_left(prs, t)
    assert prs[p] != t, "ray through a node"
    return face[(i, p-1, 1 if D[i][0] < 0 else -1)]
parl = {}
def mkpar(nodes): parl[id(nodes)] = {i: [par[i][j] for j in ns] for i, ns in nodes.items()}

# ---------- (1) the drawing ---------
seg = {}
for k in range(K):
    a, b = par[k][(k-1) % K], par[k][(k+1) % K]
    seg[k] = (min(a, b), max(a, b))
nodes, face, nf = trace(seg)
X = sum(len(n)-2 for n in nodes.values())//2
for k in range(K): assert {nodes[k][0], nodes[k][-1]} == {(k-1) % K, (k+1) % K}
assert nf == X+2, "Euler"
mkpar(nodes); out = outer_face(seg, nodes, face)
say("drawing: links", K, "proper crossings", X, "faces", nf)
cnt = {}; where = []
for p in S:
    f = locate(seg, nodes, face, p); where.append(f); cnt[f] = cnt.get(f, 0)+1
ok = None not in cnt and out not in cnt and len(cnt) == nf-1 and set(cnt.values()) == {1}
say("DRAWING one point per bounded face, none outside:", ok)

# ---------- the mesh M ---------
MESH = [k for k in range(1, q-1)]           # links of mesh indices
Mseg = {k: seg[k] for k in MESH}
l0, lh = 0, q-1
Mseg[l0] = (par[l0][frame[h+1]], par[l0][frame[q-1]])
Mseg[lh] = (par[lh][frame[h+1]], par[lh][frame[q-1]])
for i in range(q):
    if i in (0, h): continue
    assert Mseg[frame[i]] == (par[frame[i]][frame[(i-h) % q]], par[frame[i]][frame[(i+h) % q]])
Mn, Mf, Mnf = trace(Mseg); mkpar(Mn); Mout = outer_face(Mseg, Mn, Mf)
say("mesh faces (bounded)", Mnf-1)
Mlines = {}
for (i, p, s), f in Mf.items(): Mlines.setdefault(f, set()).add(i)
Mpos = {i: {j: p for p, j in enumerate(ns)} for i, ns in Mn.items()}

INNER = [0]+list(range(q-1, K))
def walk(i):
    """sorted parameters where inner line i crosses M (its part in M left out), and the faces between"""
    ts = []
    for j in Mseg:
        if j == i: continue
        t = par[j][i]
        if Mseg[j][0] <= t <= Mseg[j][1]:
            if i == l0 and par[i][j] < Mseg[l0][1]: continue
            if i == lh and par[i][j] > Mseg[lh][0]: continue
            ts.append((par[i][j], j))
    ts.sort()
    fs = [None]*(len(ts)+1)
    def side(j, d):                       # face on side d of the M-edge of j at line i
        s = 1 if cr(D[j], d) > 0 else -1
        prs = parl[id(Mn)][j]; t = par[j][i]
        p = bisect.bisect_left(prs, t)
        if prs[p] == t:
            assert i in (l0, lh)
            f1 = Mf[(j, p-1, s)]; f2 = Mf[(j, p, s)]; assert f1 == f2; return f1
        return Mf[(j, p-1, s)]
    back = (-D[i][0], -D[i][1])
    for m, (t, j) in enumerate(ts):
        fw = side(j, D[i]) if not (i == lh and m == len(ts)-1) else "M"
        bk = side(j, back) if not (i == l0 and m == 0) else "M"
        if m > 0: assert fs[m] == bk, "walk inconsistent"
        fs[m] = bk; fs[m+1] = fw
    return ts, fs
WALK = {i: walk(i) for i in INNER}
for i in INNER:
    ts, fs = WALK[i]
    assert fs[0] in (Mout, "M") and fs[-1] in (Mout, "M"), i
def at(i, t):
    ts, fs = WALK[i]; p = bisect.bisect_left([x[0] for x in ts], t); return p, fs[p]

# ---------- zones ---------
isg = {k: (k-q) % 3 != 0 for k in range(q, K)}       # conn, g, g, conn, ...
G = [k for k in range(q, K) if isg[k]]; C = [k for k in range(q, K) if not isg[k]]
assert len(G) == 12 and len(C) == 7
zones = {"A": (0, K-1), "B": (q-1, q)}
for k in range(q, K-1):
    if isg[k] != isg[k+1]: zones["P%d" % k] = (k, k+1)
zones["S"] = tuple(G)
assert len(zones) == 15
zf = {}; zint = {}
for z, ls in zones.items():
    fs = set()
    for i in ls:
        ps = set()
        for j in ls:
            if j != i:
                p, f = at(i, par[i][j]); ps.add(p); fs.add(f)
        assert len(ps) == 1; zint[z, i] = ps.pop()
    assert len(fs) == 1, ("zone not in one face", z, fs)
    zf[z] = fs.pop()
assert len(set(zf.values())) == 15 and Mout not in zf.values()
say("H2: every zone in one mesh face, 15 different faces")
ends = {i: [z for z in zones if i in zones[z]] for i in INNER}
Tint = {}
for i in INNER:
    e = [zint[z, i] for z in ends[i]]
    if i == l0: r = (1, e[0]-1); far = {ends[i][0]: 1}
    elif i == lh: r = (e[0]+1, len(WALK[i][0])-1); far = {ends[i][0]: -1}
    else:
        assert len(e) == 2; r = (min(e)+1, max(e)-1)
        far = {z: (-1 if zint[z, i] == min(e) else 1) for z in ends[i]}
    assert r[0] <= r[1]
    Tint[i] = (r, far)
Tf = {i: WALK[i][1][Tint[i][0][0]:Tint[i][0][1]+1] for i in INNER}
ca = set()
for a in range(1, q):
    k = frame[a]; n = Mn[k]; assert lam[n[-1]] == (a+h) % q
    f = Mf[(k, len(n)-2, 1)]; assert f != Mout and Mf[(k, len(n)-2, -1)] == Mout; ca.add(f)       # circle side = left
    k2 = frame[(a+h) % q]; assert Mf[(k2, 0, 1)] == f and Mf[(k2, 0, -1)] == Mout
zset = set(zf.values())
for i in INNER:
    fs = Tf[i]
    assert len(set(fs)) == len(fs)
    assert Mout not in fs and not (set(fs) & zset) and not (set(fs) & ca), ("H2 route", i)
assert not (zset & ca)
for z, ls in zones.items():
    for i in ls:
        ts, fs = WALK[i]; p = zint[z, i]; lo, hi = ts[p-1][0], ts[p][0]
        for j in INNER:
            if j != i and lo < par[i][j] < hi: assert j in ls, ("H2 foreign line", z, i, j)
say("H2: ok; no route meets a zone, a face F_a or the outside")
Tfaces = {}
for i in INNER:
    for f in Tf[i]: Tfaces.setdefault(f, []).append(i)

# ---------- spots -----------
def sgn(l, p): v = l[0]*p[0]+l[1]*p[1]-l[2]; return (v > 0)-(v < 0)
spots = {k: [] for k in range(K)}; SP = []
for m in range(480):
    p, r = S[2*m], S[2*m+1]
    sep = [k for k in range(K) if sgn(L[k], p)*sgn(L[k], r) < 0]
    assert len(sep) == 1, ("spot pair", m, sep)
    k = sep[0]; a, b, c = L[k]
    vp = a*p[0]+b*p[1]-c; vr = a*r[0]+b*r[1]-c
    w = vp-vr; x = (vp*r[0]-vr*p[0], vp*r[1]-vr*p[1], w)
    if w < 0: x = tuple(-v for v in x)
    dx = (p[0]-r[0], p[1]-r[1]); nn = a*dx[0]+b*dx[1]
    assert 2*nn*nn >= (a*a+b*b)*(dx[0]**2+dx[1]**2), "angle"
    dmax2 = dx[0]**2+dx[1]**2
    assert dmax2*10**78 < U*U, "pair distance"           # |x+ - x-| < 1e-39
    t = F(D[k][0]*x[0]+D[k][1]*x[1], x[2])
    assert seg[k][0] < t < seg[k][1]
    spots[k].append(t); SP.append((k, x))
    if k in (l0, lh) or k >= q:
        pp, f = at(k, t); assert Tint[k][0][0] <= pp <= Tint[k][0][1], "inner spot not on its route"
        assert f not in zset
    else:
        prs = parl[id(Mn)][k]; pp = bisect.bisect_left(prs, t); assert prs[pp] != t
        assert Mf[(k, pp-1, 1)] not in zset and Mf[(k, pp-1, -1)] not in zset
        assert Mout not in (Mf[(k, pp-1, 1)], Mf[(k, pp-1, -1)])
assert all(len(v) >= 3 for v in spots.values()), sorted(len(v) for v in spots.values())[:3]
assert len(set(where[:960])) == 960
say("H4: spots per line min", min(map(len, spots.values())), "960 regions different, none in a zone")

# ---------- H3 -----------
minspot = {k: (min(v), max(v)) for k, v in spots.items()}
steps = []
for z, ls in zones.items():
    for i in ls:
        ts, fs = WALK[i]; s = Tint[i][1][z]; p = zint[z, i]
        n = 0; good = False
        while True:
            # leave face number p through crossing
            tcross = ts[p] if s > 0 else ts[p-1]
            if n == 0: t_exit = tcross[0]
            jm = tcross[1]
            assert jm not in (l0, lh)
            assert minspot[jm][0] < par[jm][i] < minspot[jm][1], "H4 crossing not between spots"
            if n > 0 and good: break
            p += s; n += 1; f = fs[p]
            assert f not in (Mout, "M"), ("H3: outside reached", z, i)
            # inner lines met inside face f on line i
            lo, hi = ts[p-1][0], ts[p][0]
            met = [j for j in INNER if j != i and lo < par[i][j] < hi]
            assert not met, ("H3: inner line met", z, i, met)
            good = f not in zset and f not in Tfaces and not (Mlines[f] & {l0, lh})
        steps.append(n)
        f = fs[p]
        for k in Mlines[f]:
            # the edge of the blocking face f on line k (convex face: one segment)
            pps = [pp for pp in range(len(Mn[k])-1) if Mf[(k, pp, 1)] == f or Mf[(k, pp, -1)] == f]
            lo2 = par[k][Mn[k][min(pps)]]; hi2 = par[k][Mn[k][max(pps)+1]]
            assert minspot[k][0] < lo2 and hi2 < minspot[k][1], "H4 edge of blocking face not between spots"
say("H3: ok for", len(steps), "overshoots; mesh faces crossed up to the blocking face: at most", max(steps))

# ---------- the points: 1 + number of routes + number of their crossings per mesh face, 2 per turn zone, 12 in the switch ----------
inM = {}
for p in S:
    f = locate(Mseg, Mn, Mf, p); inM[f] = inM.get(f, 0)+1
assert Mout not in inM and None not in inM
xc = {}
for i in INNER:
    (r0, r1), _ = Tint[i]; ts, fs = WALK[i]
    for j in INNER:
        if j > i and par[i][j] is not None:
            p, f = at(i, par[i][j]); p2, f2 = at(j, par[j][i])
            if r0 <= p <= r1 and Tint[j][0][0] <= p2 <= Tint[j][0][1]:
                assert f == f2; xc[f] = xc.get(f, 0)+1
inv = {f: z for z, f in zf.items()}
for f in range(Mnf):
    if f == Mout: continue
    want = (12 if inv[f] == "S" else 2) if f in inv else 1+len(Tfaces.get(f, []))+xc.get(f, 0)
    assert inM.get(f, 0) == want, ("points in mesh face", f, inM.get(f), want)
say("points per mesh face: ok; crossings of two routes:", sum(xc.values()))

# ---------- the pairs are close enough for Lemma 2.1 ----------
xy = [(F(x[0], x[2]*U), F(x[1], x[2]*U)) for k, x in SP]
assert max(abs(v) for p in xy for v in p) < 27
assert all((xy[a][0]-xy[b][0])**2+(xy[a][1]-xy[b][1])**2 > F(1, 625) for a in range(480) for b in range(a) if SP[a][0] == SP[b][0]), "spots of one line too close"
say("two spots on the same line have distance > 1/25: ok")
# a link that serves the three spots of a line passes within 1e-39 of two points of the line whose coordinates are below 27 and whose
# distance is > 1/25, so the normalised coefficients of its line differ from those of the given line by less than 1e-35: all signs survive
nrm = [math.isqrt(a*a+b*b)+1 for a, b, c in L]
lim = F(1, 10**28)
m2 = min(F(abs(cr(L[i], L[j])), nrm[i]*nrm[j]) for i in range(K) for j in range(i))
m3 = None
for i in range(K):
    for j in range(i+1, K):
        x, y, w = pt(i, j)
        w0 = abs(cr(L[i], L[j]))
        for k in range(j+1, K):
            v = abs(L[k][0]*x+L[k][1]*y-L[k][2]*w)
            # normalised determinant = v / (U n_i n_j n_k)
            if m3 is None or v*m3[1] < m3[0]*(U*nrm[i]*nrm[j]*nrm[k]): m3 = (v, U*nrm[i]*nrm[j]*nrm[k])
mp = None
for m, p in enumerate(S):
    for k, (a, b, c) in enumerate(L):
        if m < 960 and SP[m//2][0] == k: continue
        v = abs(a*p[0]+b*p[1]-c)
        if mp is None or v*mp[1] < mp[0]*(U*nrm[k]): mp = (v, U*nrm[k])
say("smallest normalised 2x2 det %.2e, 3x3 det %.2e, distance point-foreign line %.2e" % (float(m2), float(F(*m3)), float(F(*mp))))
assert m2 > lim and F(*m3) > lim and F(*mp) > lim
say("all of them > 1e-28, so the pairs are close enough: ok")

# ---------- pairings in the zone, with the lines of the instance ----------
base = []; dirs = []
Sg = zones["S"]
for i in Sg:
    s = -Tint[i][1]["S"]                 # towards its route
    x, y, w = pt(i, [j for j in Sg if j != i][0]); base.append((F(x, w*U), F(y, w*U))); dirs.append((D[i][0]*s, D[i][1]*s))
s, orderz = gad.prepare(base, dirs)
rk = [[None]*12 for _ in range(12)]
for i in range(12):
    srt = sorted(x for x in s[i] if x is not None)
    for j in range(12):
        if s[i][j] is not None: rk[i][j] = srt.index(s[i][j])
val = [p for p in gad.pairings(list(range(12))) if all(k == 1 for k in gad.faces(p, rk, orderz, dirs))]
say("valid pairings of the instance's zone:", len(val))
partner = {i: [j for j in ((i-1), (i+1)) if j in Sg][0] for i in Sg}
now = sorted(tuple(sorted((Sg.index(i), Sg.index(partner[i])))) for i in Sg if i < partner[i])
say("the drawing uses one of them:", now in [sorted(v) for v in val])
ok = ok and len(val) == 2 and now in [sorted(v) for v in val]; say("PASS" if ok else "FAIL"); sys.exit(not ok)
