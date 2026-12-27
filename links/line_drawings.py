# Theorem A and Theorem D(i): the drawings of the proofs are built from the layouts and verified. Also used as a module.
#   python line_drawings.py worst     Theorem A, upper bounds (Lemmas 2.3 and 3.3, Section 4.1)
#   python line_drawings.py near      Theorem D(i) = Theorem 5.2, upper bound (Lemma 5.1, needles)
#   python line_drawings.py control   spoiled inputs; must end with FAIL
import itertools
import random
import sys
from drawing import F, orient, verify, show, finish
from layouts import Layout, chain, glue, place, polygon, slopes, tables

P = {k: v[0] for k, v in tables()[0].items()}


def ev(c):
    """the even one of c+1 and c+2"""
    return c+1 if c % 2 else c+2


def worst_layout(n):
    """the layout of Section 4.1 for n >= 2 points on a line"""
    if n == 2:
        return P['P2']
    if n == 3:
        return glue(P['P2'], P['P2'])
    if n == 4:
        return P['P4']
    if n % 2 == 0:
        return glue(P['P2'], worst_layout(n-1))
    c = P['P5'] if n % 4 == 1 else P['P7']
    while c.n < n+1:
        c = glue(c, P['P5'])
    return c


def left_out(L):
    """the intervals between consecutive components of the crossing graph of U"""
    comps = L.graph(L.U)[1]
    return {c[-1] for c in comps[:-1]}


def worst_drawing(xs, rng):
    """drawing of the points (x, 0), x in xs (increasing), by Lemma 3.3"""
    n = len(xs)
    if n == 1:
        return [(xs[0]-F(1, 10), F(-1, 10)), (xs[0]+F(1, 10), F(-1, 10)), (xs[0], F(1, 10))]
    L = worst_layout(n)
    L.check()
    t = place(xs, left_out(L), L.n)
    return polygon(L, t, slopes(L, t, rng))


def general_drawing(pts, rng):
    """drawing of points with increasing abscissae by Lemma 2.3: the drawing of the projections, stretched vertically"""
    V = worst_drawing([p[0] for p in pts], rng)
    stretch = F(1)
    while stretch < 10**120:
        W = [(v[0], v[1]*stretch) for v in V]
        if verify(W, pts)[0]:
            return W
        stretch *= 1000
    raise ValueError("Lemma 2.3")


def run_worst():
    rng = random.Random(7)
    bad = sets = 0
    links = {}
    for n in range(1, 26):
        want = {1: 3, 3: 6}.get(n, ev(n))
        for _ in range(3 if n < 14 else 1):
            xs = [F(rng.randint(0, 9), 3)]
            for _ in range(n-1):
                xs.append(xs[-1]+F(rng.randint(1, 40), rng.randint(1, 9)))
            v = verify(worst_drawing(xs, rng), [(x, F(0)) for x in xs], want)
            pts = [(x, F(rng.randint(-50, 50), 7)) for x in xs]
            w = verify(general_drawing(pts, rng), pts, want)
            sets += 2
            for r in (v, w):
                if not r[0]:
                    bad += 1
                    print("n = %d: %s" % (n, show(r)))
        links[n] = want
    print("links used:", " ".join("%d:%d" % x for x in links.items()))
    print("Theorem A: %d point sets, n = 1 to 25, half of them on a line; rejected %d" % (sets, bad))
    return bad == 0


def near_layout(c, above, below, rng):
    d = above+below
    rest = c-1-6*d if c % 2 else c-2-6*d
    if rest < 0 or rest == 2 or (rest == 0 and d == 0):
        raise ValueError("c is not covered by Theorem D(i)")
    s = 1 if rest % 4 == 2 else 0
    seq = [P['G']]*above+[P['G'].mirror()]*below+[P['P7']]*s
    seq += [P['P5'] if rng.random() < .5 else P['P5'].mirror() for _ in range((rest-6*s)//4)]
    rng.shuffle(seq)
    if c % 2 == 0:
        seq = [P['P2']]+seq
    return chain(*seq)


def disjoint_triangles(qs, intervals, rng):
    """Lemma 5.1 by the turning line: the points in the order of the intervals"""
    if len(qs) == 1:
        return list(qs)
    o = intervals[0][1]+(intervals[1][0]-intervals[0][1])*F(rng.randint(1, 99), 100)
    qs = sorted(qs, key=lambda q: (q[0]-o)/q[1])
    if (qs[0][0]-o)/qs[0][1] == (qs[1][0]-o)/qs[1][1]:
        return disjoint_triangles(qs, intervals, rng)
    return [qs[0]]+disjoint_triangles(qs[1:], intervals[1:], rng)


def separated(A, B):
    """is the line of a side of A or B between the two triangles?"""
    for S, T in ((A, B), (B, A)):
        for k in range(3):
            a, b, z = S[k], S[(k+1) % 3], S[(k+2) % 3]
            if all(orient(a, b, x) == -orient(a, b, z) for x in T):
                return True
    return False


def near_drawing(xs, above, below, rng):
    """drawing of the points (x, 0), x in xs, and the points of the lists above and below, by the proof of Theorem 5.2"""
    c = len(xs)
    L = near_layout(c, len(above), len(below), rng)
    L.check()
    fu, cu = L.graph(L.U)
    fd, cd = L.graph(L.D)
    if not (fu and fd and len(cd) == 1 and len(cu) == (1 if c % 2 else 2)):
        raise ValueError("crossing graphs")
    t = place(xs, left_out(L), L.n)
    up = {}
    for M, qs, sg in ((L.U, above, 1), (L.D, below, -1)):
        bases = sorted(p for p in M if not L.low(p))
        if not bases:
            continue
        order = disjoint_triangles([(q[0], sg*q[1]) for q in qs], [(t[i], t[j]) for i, j in bases], rng)
        e = F(1, 1000)
        while True:
            tri = []
            for (i, j), q in zip(bases, order):
                b = (t[i]+t[j])/2
                tri.append([(t[i], F(0)), (t[j], F(0)), (b+(q[0]-b)*(1+e), q[1]*(1+e))])
            if all(separated(A, B) for A, B in itertools.combinations(tri, 2)):
                break
            e /= 50
            if e < F(1, 10**40):
                raise ValueError("Lemma 5.1")
        for (i, j), T in zip(bases, tri):
            for x in (i, j):
                up[x] = (T[2][0]-t[x])/(sg*T[2][1])
    h = min([abs(q[1]) for q in above+below] or [F(1)])
    m = slopes(L, t, rng, up, big=4*(t[-1]-t[0])/h)
    return polygon(L, t, m)


def run_near():
    rng = random.Random(11)
    cases = [(c, d) for d in range(5) for c in sorted({6*d+1, 6*d+2}.union(range(6*d+5, 6*d+11))) if d or c >= 5]
    sets = bad = 0
    for c, d in cases:
        for _ in range(3 if d < 4 else 1):
            xs = [F(0)]
            for _ in range(c-1):
                xs.append(xs[-1]+F(rng.randint(1, 30), rng.randint(1, 7)))
            w = max(1, int(xs[-1]))
            off = [(F(rng.randint(-100*w, 200*w), 100)+F(rng.randint(1, 9), 1009),
                    rng.choice((1, -1))*F(rng.randint(1, 3000), 100)) for _ in range(d)]
            above, below = [q for q in off if q[1] > 0], [q for q in off if q[1] < 0]
            v = verify(near_drawing(xs, above, below, rng), [(x, F(0)) for x in xs]+above+below, ev(c))
            sets += 1
            if not v[0]:
                bad += 1
                print("c = %d, d = %d: %s" % (c, d, show(v)))
    print("Theorem D(i): %d point sets, d = 0 to 4 points off the line, c in {6d+1, 6d+2} (d >= 1) and "
          "6d+5 <= c <= 6d+10, ev(c) links; rejected %d" % (sets, bad))
    return bad == 0


def run_control():
    rng = random.Random(5)
    xs = [F(0), F(3), F(4), F(9), F(11)]
    V = worst_drawing(xs, rng)
    S = [(x, F(0)) for x in xs]
    good = verify(V, S, 6)
    print("five points on a line:", show(good))
    moved = verify(V, [S[0], (F(1, 100), F(0))]+S[2:], 6)
    print("the second point moved next to the first one:", show(moved))
    # the size orders of P5 that violate the conditions
    L = P['P5']
    kinds = {}
    for o in itertools.permutations(range(5)):
        B = Layout(6, L.U, L.D, o)
        try:
            B.check()
        except ValueError as e:
            k = str(e).split(" at ")[0]
        else:
            t = place(xs, set(), 6)
            k = "all conditions hold, drawing "+show(verify(polygon(B, t, slopes(B, t, rng)), S, 6))
        kinds[k] = kinds.get(k, 0)+1
    print("the 120 size orders of P5:", "; ".join("%s: %d" % x for x in sorted(kinds.items())))
    ys = [F(2*k+1, 2) for k in range(7)]
    q = (F(7), F(6))
    V = near_drawing(ys, [q], [], rng)
    T = [(x, F(0)) for x in ys]
    print("seven points on a line and (7,6):", show(verify(V, T+[q], 8)))
    out = verify(V, T+[(F(7), F(7))], 8)
    print("(7,6) replaced by (7,7), beyond the needle:", show(out))
    return moved[0] or out[0]


if __name__ == '__main__':
    runs = {'worst': run_worst, 'near': run_near, 'control': run_control}
    if len(sys.argv) != 2 or sys.argv[1] not in runs:
        sys.exit("usage: python line_drawings.py worst | near | control")
    finish(runs[sys.argv[1]]())
