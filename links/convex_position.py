# Theorem B: the snakes of Section 6 are built and verified.
#   python convex_position.py regular FIRST LAST   regular n-gons with plain joints (Propositions 6.3 and 6.8)
#   python convex_position.py general FIRST LAST   other convex polygons with tents, n = 25 to 40 (Proposition 6.8), for the
#                                                  polygons with the numbers FIRST to LAST
#   python convex_position.py control              spoiled inputs; must end with FAIL
# Floating point is used only to choose the vertex v and the direction of the line l of Lemmas 6.5 and 6.6; the lines are
# then rational, and the verifier is exact.
import math
import random
import sys
from drawing import F, orient, regular, verify, show, finish


def meet(p, u, q, v):
    """intersection of the lines p+tu and q+sv, None if they are parallel"""
    d = u[0]*v[1]-u[1]*v[0]
    if d == 0:
        return None
    t = ((q[0]-p[0])*v[1]-(q[1]-p[1])*v[0])/d
    return (p[0]+t*u[0], p[1]+t*u[1])


def ahead(p, q, u):
    """is q on the open ray from p in the direction u, for a point q of the line p+tu?"""
    return (q[0]-p[0])*u[0]+(q[1]-p[1])*u[1] > 0


def choose_feet(H, start, doubled, fraction):
    """the feet 1, 2, ...: one on every edge, two on an edge whose first foot is in doubled; H counterclockwise, the
    vertex with the number start lies in the arc (2M,1). fraction(k): places of k feet on an edge"""
    n = len(H)
    feet = {}
    f = 1
    for e in range(n):
        a, b = H[(start+e) % n], H[(start+e+1) % n]
        for s in fraction(2 if f in doubled else 1):
            feet[f] = (a[0]+s*(b[0]-a[0]), a[1]+s*(b[1]-a[1]))
            f += 1
    if len(feet) != n+len(doubled):
        raise ValueError("feet")
    return feet


def snake(feet, version, tents=None, empty=None, eta=None):
    """the polygon of Section 6.2 for the version 3 or 4 of the junction joints. tents: None for plain joints, otherwise
    (v, direction, outer normal, epsilon). empty: i if the arc (2i,2i+1) carries no vertex; then the crossing of
    E_{i-1} and E_i is removed as in the proof of Proposition 6.8, with new vertices at a distance given by eta."""
    M = len(feet)//2
    if M % 3 == (1 if version == 3 else 2):
        raise ValueError("this version gives several closed curves")
    E = {0: (1, 3), M-1: (2*M-2, 2*M)}
    E.update({i: (2*i, 2*i+3) for i in range(1, M-1)})
    after = {i: i+3 for i in range(M-3)}
    after.update({M-3: 1, M-2: 2, M-1: 0} if version == 3 else {M-3: 2, M-2: 0, M-1: 1})
    level = {M-1: 1, M-3: 2, M-2: 3} if version == 3 else {M-2: 1, M-1: 2, M-3: 3}
    u = {i: (feet[b][0]-feet[a][0], feet[b][1]-feet[a][1]) for i, (a, b) in E.items()}
    V = []
    end = {}                            # chord i lies on the link that ends at the vertex end[i]
    i = 0
    while True:
        j = after[i]
        h, t = feet[E[i][1]], feet[E[j][0]]
        end[i] = len(V)
        if tents and i in level:
            v, along, normal, eps = tents
            q = (v[0]+eps*level[i]*normal[0], v[1]+eps*level[i]*normal[1])
            A, B = meet(h, u[i], q, along), meet(t, u[j], q, along)
            if A is None or B is None or not ahead(h, A, u[i]) or not ahead(B, t, u[j]):
                raise ValueError("no tent from chord %d to chord %d" % (i, j))
            V += [A, B]
        else:
            Z = meet(h, u[i], t, u[j])
            if Z is None or not ahead(h, Z, u[i]) or not ahead(Z, t, u[j]):
                raise ValueError("no plain joint from chord %d to chord %d" % (i, j))
            V.append(Z)
        i = j
        if i == 0:
            break
    if len(end) != M:
        raise ValueError("several closed curves")
    if empty is None:
        return V
    j1, j2 = sorted((end[empty-1]-1, end[empty]-1))     # the chords lie on the links from V[j1] and V[j2]
    if j1 < 0:
        V = V[-1:]+V[:-1]
        j1, j2 = j1+1, j2+1
    a, b = E[empty-1][0], E[empty][0]
    X = meet(feet[a], u[empty-1], feet[b], u[empty])

    def close(p, q):
        return (X[0]+eta*(p[0]+q[0]-2*X[0]), X[1]+eta*(p[1]+q[1]-2*X[1]))
    k = len(V)
    return V[:j1+1]+[close(V[j1], V[j2])]+V[j1+1:j2+1][::-1]+[close(V[j1+1], V[(j2+1) % k])]+V[j2+1:]


def midpoints(k):
    return [F(1, 2)] if k == 1 else [F(1, 2)-F(1, 10**5), F(1, 2)+F(1, 10**5)]


def regular_drawing(n, version, rng):
    """the drawing of Proposition 6.3 (n odd) or of the last part of Proposition 6.8 (n even), and the regular n-gon"""
    H = regular(n)
    M = (n+1)//2 if n % 2 else (n+2)//2
    doubled = {2*M-1 if version == 3 else 2*M-2}
    if n % 2:
        return snake(choose_feet(H, 0, doubled, midpoints), version), H, M
    i = rng.randint(4, M-4) if M >= 8 else 4
    return snake(choose_feet(H, 0, doubled | {2*i}, midpoints), version, None, i, F(1, 10**7)), H, M+2


def run_regular(first, last):
    rng = random.Random(9)
    drawings = bad = 0
    done = []
    for n in range(first, last+1):
        found = 0
        for version in (3, 4):
            if (n+2-n % 2)//2 % 3 == (1 if version == 3 else 2):
                continue
            try:
                V, H, want = regular_drawing(n, version, rng)
                v = verify(V, H, want)
            except ValueError as e:
                v = False, str(e)
            if v[0]:
                found += 1
            else:
                print("n = %d, version J%d: %s" % (n, version, show(v)))
        drawings += found
        bad += not found
        if found:
            done.append("%d:%d" % (n, want))
    print("regular n-gons with a drawing, n:links, (n+1)/2 links for odd n and n/2+3 for even n: %s" % " ".join(done))
    print("%d values of n, %d drawings; values of n without a drawing: %d" % (last-first+1, drawings, bad))
    return last >= first and bad == 0


def hull(P):
    P = sorted(set(P))

    def half(Q):
        r = []
        for p in Q:
            while len(r) > 1 and orient(r[-2], r[-1], p) <= 0:
                r.pop()
            r.append(p)
        return r[:-1]
    return half(P)+half(P[::-1])


KINDS = ('random edges', 'far vertex', 'two flat arcs', 'three flat arcs', 'arc of a circle and one point')


def convex_polygon(number):
    """a convex polygon with 25 to 40 vertices, counterclockwise"""
    rng = random.Random(4000+number)
    kind = KINDS[number % 5]
    while True:
        n = rng.randint(25, 40)
        P = []
        if kind == 'random edges':
            v = [(rng.randint(-50, 50), rng.randint(-50, 50)) for _ in range(n-1)]
            v.append((-sum(x for x, _ in v), -sum(y for _, y in v)))
            p = (F(0), F(0))
            for w in sorted(v, key=lambda w: math.atan2(w[1], w[0])):
                p = (p[0]+w[0], p[1]+w[1])
                P.append(p)
        elif kind == 'far vertex':
            P = [(F(k), F(k*(n-2-k), 50)) for k in range(n-1)]+[(F(n, 2)+rng.randint(-5, 5), F(-rng.randint(1, 400)))]
        elif kind == 'two flat arcs':
            m = n//2
            P = [(F(k), -F((k+1)*(n-k), 300)) for k in range(m)]
            P += [(F(k)+F(1, 3), 5+F((k+1)*(n-k), 200)) for k in range(n-m)]
        elif kind == 'three flat arcs':
            C = [(F(0), F(0)), (F(100), F(0)), (F(30), F(70))]
            for q in range(3):
                a, b = C[q], C[(q+1) % 3]
                m = n//3+(q < n % 3)
                d = (b[0]-a[0], b[1]-a[1])
                for k in range(m):
                    s = F(k+1, m+1)+F(rng.randint(-9, 9), 1000)
                    h = s*(1-s)/30
                    P.append((a[0]+s*d[0]+h*d[1], a[1]+s*d[1]-h*d[0]))
        else:
            P = [((s*s-1)/(1+s*s), 2*s/(1+s*s)) for s in (F(17*(2*k-n+2), 10*(n-2)) for k in range(n-1))]
            P.append((F(rng.randint(130, 190), 100), F(rng.randint(-8, 8), 100)))
        H = hull(P)
        if len(H) == n:
            return H, kind, rng


def general_drawing(H, rng):
    """the drawing of Proposition 6.8 with tents at the vertex v of Lemma 6.5"""
    n = len(H)
    alpha = []                          # exterior angles
    for k in range(n):
        a, b, c = H[k-1], H[k], H[(k+1) % n]
        alpha.append((math.atan2(c[1]-b[1], c[0]-b[0])-math.atan2(b[1]-a[1], b[0]-a[0])) % (2*math.pi))
    nine = [([(s+k) % n for k in range(9)]) for s in range(n)]
    good = [v for v in range(n) if all(sum(alpha[k] for k in w) < math.pi-1e-9 for w in nine if v not in w)]
    if not good:
        raise ValueError("Lemma 6.5")
    v = rng.choice(good)
    M = (n+1)//2 if n % 2 else (n+2)//2
    version = rng.choice([x for x in (3, 4) if M % 3 != (1 if x == 3 else 2)])
    doubled = {rng.choice((2*M-1, 1) if version == 3 else (2*M-2, 2))}
    i = None
    if n % 2 == 0:
        i = rng.randint(4, M-4)
        doubled.add(2*i)
    feet = choose_feet(H, v, doubled, lambda k: [F(rng.randint(1, 999), 1000)] if k == 1 else
                       [F(rng.randint(1, 400), 1000), F(rng.randint(500, 999), 1000)])
    # direction of l, Lemma 6.6
    a, b = H[v-1], H[v]

    def turned(x, y, ref):
        """direction of xy as a number in [ref, ref+2 pi)"""
        return ref+((math.atan2(float(y[1]-x[1]), float(y[0]-x[0]))-ref) % (2*math.pi))
    before = math.atan2(b[1]-a[1], b[0]-a[0])
    behind = before+alpha[v]
    d2 = turned(feet[4], feet[7], behind)
    dm = turned(feet[2*M-6], feet[2*M-3], before-2*math.pi)
    lo, hi = max(before, d2-math.pi), min(behind, dm+math.pi)
    if not lo < hi:
        raise ValueError("Lemma 6.6")
    delta = (lo+hi)/2
    along = (F(math.cos(delta)).limit_denominator(10**8), F(math.sin(delta)).limit_denominator(10**8))
    eps = F(1, 100)
    want = M+3 if n % 2 else M+5
    r = False, "epsilon"
    while eps > F(1, 10**24):
        try:
            V = snake(feet, version, (H[v], along, (along[1], -along[0]), eps), i, F(1, 10**9))
            r = verify(V, H, want)
            if r[0]:
                return V, want, version
        except ValueError as e:
            r = False, str(e)
        eps /= 100
    raise ValueError(r[1])


def run_general(first, last):
    sets = bad = 0
    count = {}
    for number in range(first, last+1):
        H, kind, rng = convex_polygon(number)
        sets += 1
        try:
            _, _, version = general_drawing(H, rng)
        except ValueError as e:
            bad += 1
            print("polygon %d (%s, n = %d): %s" % (number, kind, len(H), e))
            continue
        for k in (kind, "n odd" if len(H) % 2 else "n even", "J%d" % version):
            count[k] = count.get(k, 0)+1
    print("Theorem B: %d convex polygons with 25 to 40 vertices, (n+1)/2+3 links for odd n and n/2+6 for even n; "
          "without a verified drawing %d" % (sets, bad))
    print("; ".join("%s: %d" % (k, count[k]) for k in KINDS+("n odd", "n even", "J3", "J4") if k in count))
    return sets > 0 and bad == 0


def run_control():
    H, _, rng = convex_polygon(1)
    V, want, _ = general_drawing(H, rng)
    print("polygon 1, n = %d, %d links: %s" % (len(H), want, show(verify(V, H, want))))
    a = verify(V, H[:3]+[tuple((9*H[4][k]+H[3][k])/10 for k in (0, 1))]+H[4:], want)
    print("the fourth vertex moved close to the fifth one:", show(a))
    b = verify([(V[0][0]+1000, V[0][1]+7000)]+V[1:], H, want)
    print("one vertex of the drawing moved:", show(b))
    print("regular 13-gon and 14-gon with plain joints, where the turns are too large:")
    c = run_regular(13, 14)
    return a[0] or b[0] or c


if __name__ == '__main__':
    a = sys.argv[1:]
    if len(a) == 3 and a[0] in ('regular', 'general') and a[1].isdigit() and a[2].isdigit():
        finish((run_regular if a[0] == 'regular' else run_general)(int(a[1]), int(a[2])))
    if a == ['control']:
        finish(run_control())
    sys.exit("usage: python convex_position.py regular FIRST LAST | general FIRST LAST | control")
