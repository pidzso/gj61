# Exact verifier of straight-line sona drawings, and rational approximations of regular polygons.
# Used as a module by the other programs. All numbers are fractions of integers.
import random
from fractions import Fraction as F
from functools import cmp_to_key

_rays = random.Random(1)        # directions of the rays that locate the points


def orient(a, b, c):
    d = (b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])
    return (d > 0)-(d < 0)


def on_segment(p, q, r):
    return (orient(p, q, r) == 0 and min(p[0], q[0]) <= r[0] <= max(p[0], q[0])
            and min(p[1], q[1]) <= r[1] <= max(p[1], q[1]))


def verify(polys, pts, want=None):
    """polys: one closed polygon (list of vertices) or a list of closed polygons; pts: the points of S.
    Decides whether the union is a drawing of S: crossings proper, no three links in a point, connected, exactly one
    point in every bounded face and none in the unbounded face. want: number of links to be found.
    Returns (True or False, message, number of crossings). Reads nothing but the polygons and the points."""
    if polys and not isinstance(polys[0][0], (tuple, list)):
        polys = [polys]
    V = [tuple(map(F, v)) for p in polys for v in p]
    if len(set(V)) != len(V):
        return False, "equal vertices", 0
    E = []
    base = 0
    for p in polys:
        k = len(p)
        for i in range(k):
            E.append((base+i, base+(i+1) % k))
        base += k
    nodes = {v: i for i, v in enumerate(V)}
    on = [[(F(0), a), (F(1), b)] for a, b in E]
    X = 0
    for i in range(len(E)):
        a, b = V[E[i][0]], V[E[i][1]]
        for j in range(i+1, len(E)):
            c, d = V[E[j][0]], V[E[j][1]]
            sh = set(E[i]) & set(E[j])
            if sh:
                if len(sh) == 2:
                    return False, "double link", 0
                s = sh.pop()
                p = V[E[i][0] if E[i][1] == s else E[i][1]]
                q = V[E[j][0] if E[j][1] == s else E[j][1]]
                if orient(V[s], p, q) == 0:
                    return False, "straight or folded vertex", 0
                continue
            if max(a[0], b[0]) < min(c[0], d[0]) or max(c[0], d[0]) < min(a[0], b[0]):
                continue
            o1, o2, o3, o4 = orient(a, b, c), orient(a, b, d), orient(c, d, a), orient(c, d, b)
            if o1*o2 < 0 and o3*o4 < 0:
                den = (b[0]-a[0])*(d[1]-c[1])-(b[1]-a[1])*(d[0]-c[0])
                t = ((c[0]-a[0])*(d[1]-c[1])-(c[1]-a[1])*(d[0]-c[0]))/den
                u = ((c[0]-a[0])*(b[1]-a[1])-(c[1]-a[1])*(b[0]-a[0]))/den
                P = (a[0]+t*(b[0]-a[0]), a[1]+t*(b[1]-a[1]))
                if P in nodes:
                    return False, "three links in a point", 0
                nodes[P] = len(V)
                V.append(P)
                X += 1
                on[i].append((t, nodes[P]))
                on[j].append((u, nodes[P]))
            elif o1*o2 > 0 or o3*o4 > 0:
                continue
            elif on_segment(a, b, c) or on_segment(a, b, d) or on_segment(c, d, a) or on_segment(c, d, b):
                return False, "links touch", 0
    # the plane graph of the pieces of the links
    adj = {i: [] for i in range(len(V))}
    seg = []
    for i in range(len(E)):
        on[i].sort()
        for (_, p), (_, q) in zip(on[i], on[i][1:]):
            adj[p].append(q)
            adj[q].append(p)
            seg.append((p, q))
    seen = {0}
    stack = [0]
    while stack:
        x = stack.pop()
        for y in adj[x]:
            if y not in seen:
                seen.add(y)
                stack.append(y)
    if len(seen) != len(V):
        return False, "not connected", X
    # faces: every directed piece belongs to the face on its left
    nxt = {}
    for v in adj:
        def half(w):
            dx, dy = V[w][0]-V[v][0], V[w][1]-V[v][1]
            return (0 if (dy > 0 or (dy == 0 and dx > 0)) else 1), dx, dy

        def cmp(p, q):
            h1, x1, y1 = half(p)
            h2, x2, y2 = half(q)
            if h1 != h2:
                return h1-h2
            c = x1*y2-y1*x2
            return -1 if c > 0 else (1 if c < 0 else 0)
        L = sorted(adj[v], key=cmp_to_key(cmp))
        for k, w in enumerate(L):       # coming from w to v: leave by the next piece clockwise
            nxt[(w, v)] = (v, L[k-1])
    face = {}
    areas = []
    for h in nxt:
        if h in face:
            continue
        f = len(areas)
        A = F(0)
        g = h
        while g not in face:
            face[g] = f
            p, q = V[g[0]], V[g[1]]
            A += p[0]*q[1]-p[1]*q[0]
            g = nxt[g]
        areas.append(A)
    outer = [f for f, A in enumerate(areas) if A < 0]
    if len(outer) != 1:
        return False, "%d outer faces" % len(outer), X
    bounded = len(areas)-1
    if bounded != X+1:
        return False, "Euler's formula", X
    # locate every point: the first piece met by a ray tells the face
    used = {}
    for s, p in enumerate(pts):
        p = (F(p[0]), F(p[1]))
        tries = 0
        while True:
            tries += 1
            ray = (F(_rays.randint(-10**6, 10**6), 10**6+7), F(1))
            best = None
            bad = False
            for a, b in seg:
                A, B = V[a], V[b]
                sa = ray[0]*(A[1]-p[1])-ray[1]*(A[0]-p[0])
                sb = ray[0]*(B[1]-p[1])-ray[1]*(B[0]-p[0])
                if sa == 0 or sb == 0:
                    bad = True
                    break
                if (sa > 0) == (sb > 0):
                    continue
                if orient(A, B, p) == 0:
                    return False, "point %d on the polygon" % s, X
                t = sa/(sa-sb)
                r = A[1]+t*(B[1]-A[1])-p[1]
                if r > 0 and (best is None or r < best[0]):
                    best = (r, a, b)
            if not bad:
                break
            if tries > 20:
                return False, "no ray for point %d" % s, X
        if best is None:
            return False, "point %d outside" % s, X
        _, a, b = best
        f = face[(a, b)] if orient(V[a], V[b], p) > 0 else face[(b, a)]
        if f == outer[0]:
            return False, "point %d outside" % s, X
        if f in used:
            return False, "points %d and %d in one face" % (used[f], s), X
        used[f] = s
    if len(used) != bounded:
        return False, "%d empty faces" % (bounded-len(used)), X
    if want is not None and len(E) != want:
        return False, "%d links, not %d" % (len(E), want), X
    return True, "ok", X


def distance2(poly, pts):
    """square of the least distance between a point of pts and a link of the closed polygon poly, exact"""
    best = None
    for p in pts:
        for a, b in zip(poly, poly[1:]+poly[:1]):
            u = (b[0]-a[0], b[1]-a[1])
            s = max(F(0), min(F(1), F((p[0]-a[0])*u[0]+(p[1]-a[1])*u[1])/(u[0]**2+u[1]**2)))
            d = (a[0]+s*u[0]-p[0])**2+(a[1]+s*u[1]-p[1])**2
            if best is None or d < best:
                best = d
    return best


PI = F(314159265358979323846264338327950288, 10**35)      # |PI - pi| < 10^-34


def cos_sin(turn):
    """rational numbers within 10^-30 of cos(2 pi turn) and sin(2 pi turn), for a fraction turn. The angle is reduced
    to |x| <= pi, and 60 terms of the power series are added; pi^60/60! < 10^-50."""
    turn = F(turn)
    x = 2*PI*(turn-round(turn))
    c = s = F(0)
    term = F(1)
    for k in range(60):
        if k % 2 == 0:
            c += term if k % 4 == 0 else -term
        else:
            s += term if k % 4 == 1 else -term
        term = F(round(term*x/(k+1)*10**50), 10**50)
    return c, s


def regular(n, D=10**9, shift=0):
    """points with denominator D within 1/D of (cos 2 pi (k/n+shift), sin 2 pi (k/n+shift)), k = 0, ..., n-1:
    each coordinate is rounded to the nearest multiple of 1/D"""
    out = []
    for k in range(n):
        c, s = cos_sin(F(k, n)+shift)
        out.append((F(round(c*D), D), F(round(s*D), D)))
    return out


def show(v):
    return "ok" if v[0] else "rejected (%s)" % v[1]


def finish(ok):
    """last line of every program and its exit status"""
    print("PASS" if ok else "FAIL")
    raise SystemExit(0 if ok else 1)
