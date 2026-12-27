# The constructions used for Theorem D(ii), carried out and verified on examples.
#   python stability.py windows FIRST LAST   Proposition 8.2 for the point sets with the numbers FIRST to LAST
#   python stability.py joins                Lemma 8.1, and Case 1 of the proof of Theorem D(ii) for one point set
#   python stability.py control              spoiled inputs; must end with FAIL
import random
import sys
from drawing import F, verify, show, finish
from layouts import chain, glue, polygon, slopes, tables
from line_drawings import P, general_drawing, near_drawing
from surgery import join

STRANDS = tables()[1]


def strand_layout(kind, a, b):
    """Z(a,b) or C(a,b) for all a, b >= 0, by gluing P5 in front and behind"""
    front = behind = 0
    a0, b0 = a, b
    while a0 > 4:
        a0 -= 4
        front += 1
    while b0 > 4:
        b0 -= 4
        behind += 1
    L = STRANDS[(kind, a0, b0)]
    for _ in range(front):
        L = glue(P['P5'], L)
    for _ in range(behind):
        L = glue(L, P['P5'])
    if L.ends != [(a, a+4)] or L.n != a+b+5:
        raise ValueError("strand layout")
    return L


def windows_drawing(pts, win, rng):
    """drawing by the proof of Proposition 8.2; pts sorted by abscissa, win: the places of the windows, counted from 1.
    Returns polygon, whether P2 is inserted, the types of the windows, the number of links promised."""
    n, r = len(pts), len(win)

    def p(i):
        return pts[i-1]

    def x(i):
        return p(i)[0] if 1 <= i <= n else (p(1)[0]-1 if i < 1 else p(n)[0]+1)

    def side(line, q):
        return 1 if q[1] > line[0]*q[0]+line[1] else -1
    W = []
    for i in win:
        while True:
            u, v = F(rng.randint(1, 99), 100), F(rng.randint(1, 99), 100)
            A = [p(i)[k]+u*(p(i+1)[k]-p(i)[k]) for k in (0, 1)]
            B = [p(i+2)[k]+v*(p(i+3)[k]-p(i+2)[k]) for k in (0, 1)]
            s = (B[1]-A[1])/(B[0]-A[0])
            line = (s, A[1]-s*A[0])
            if all(q[1] != line[0]*q[0]+line[1] for q in pts):
                break
        s1, s2 = side(line, p(i-1)), side(line, p(i+4))
        W.append((line, 'C' if s1 == s2 else 'Z', s1))

    def plan(with_p2):
        """is the parity of b_r right, and the numbers (a_k, b_k)"""
        a = win[0]-2
        out = []
        for k in range(r):
            parity = a % 2 if W[k][1] == 'Z' else 1-a % 2
            if k == r-1:
                b = n-4-win[-1]
                return b % 2 == parity, out+[(a, b)]
            b = 1 if parity == 1 else 2
            out.append((a, b))
            a = win[k+1]-win[k]-7+(1 if k == 0 and with_p2 else 2)-b
    good, ab = plan(False)
    with_p2 = not good
    if with_p2:
        good, ab = plan(True)
        if not good:
            raise ValueError("parity")
    parts = []
    for (line, kind, s1), (a, b) in zip(W, ab):
        L = strand_layout(kind, a, b)
        parts.append(L.mirror() if (s1 == 1) == (kind == 'Z') else L)       # start below in Z(a,b), above in C(a,b)
    if with_p2:
        parts.insert(1, P['P2'])
    L = chain(*parts)
    L.check()
    # abscissae of the items: verticals in the gaps, starts close to p_{i-1}, finishes close to p_{i+4}
    free = {g for i in win for g in (i-2, i, i+2, i+4)}
    items = []
    for g in range(n+1):
        for i in win:
            if g == i-2:
                items.append(('s', x(i-1)-(x(i-1)-x(i-2))/50))
            if g == i+4:
                items.append(('f', x(i+4)+(x(i+5)-x(i+4))/50))
        if g not in free:
            items.append(('v', (x(g)+x(g+1))/2, g))
    if with_p2:                         # the two middle items of P2 stand in one gap between the first two strands
        k = parts[0].n-1
        g = items[k][2]
        items[k:k+1] = [('v', (2*x(g)+x(g+1))/3, g), ('v', (x(g)+2*x(g+1))/3, g)]
        if not win[0]+4 < g < win[1]-2:
            raise ValueError("place of P2")
    if len(items) != L.n or [(k, q[0]) for k, q in enumerate(items) if q[0] != 'v'] != \
            [y for a, b in L.ends for y in ((a, 's'), (b, 'f'))]:
        raise ValueError("items")
    t = [q[1] for q in items]
    m = slopes(L, t, rng)
    # flatten: the slopes are multiplied by a small number, so that the items are nearly vertical inside the strip
    Y = max([abs(q[1]) for q in pts]+[abs(line[0]*z+line[1]) for line, *_ in W for z in (pts[0][0], pts[-1][0])])+1
    every = sorted(t+[q[0] for q in pts])
    gap = min(b-a for a, b in zip(every, every[1:]))
    small = gap/(100*Y*max(abs(s) for s in m.values()))
    m = {k: small*s for k, s in m.items()}
    mid = {}
    for (line, *_), e in zip(W, L.ends):
        mid[e] = []
        for k in e:                     # the item meets the line of the window
            y = (line[0]*t[k]+line[1])/(1-line[0]*m[k])
            mid[e].append((t[k]+m[k]*y, y))
    return polygon(L, t, m, mid), with_p2, ''.join(w[1] for w in W), n+2-r if with_p2 else n+1-r


def window_set(number):
    """a point set with r = 2 to 5 windows, and the places of the windows"""
    rng = random.Random(1000+number)
    while True:
        r = rng.choice((2, 2, 2, 3, 3, 4, 5))
        win = [rng.randint(2, 6)]
        for _ in range(r-1):
            win.append(win[-1]+rng.randint(9, 12))
        n = win[-1]+4+rng.randint(0, 6)
        xs = [F(0)]
        for _ in range(n-1):
            xs.append(xs[-1]+F(rng.randint(1, 20), rng.randint(1, 5)))
        kind = rng.choice(('random', 'parabola', 'line'))
        if kind == 'random':
            pts = [(x, F(rng.randint(-100, 100), 9)) for x in xs]
        elif kind == 'parabola':
            pts = [(x, x*x/50) for x in xs]
        else:                           # one point in every window is off the line
            pts = [(x, F(0)) for x in xs]
            for i in win:
                j = i-1+rng.randint(0, 3)
                pts[j] = (xs[j], F(rng.choice((-1, 1))*rng.randint(1, 50), 7))
        if not any(on_line(pts[i-1:i+3]) for i in win):
            return pts, win, rng


def on_line(q):
    return all((b[1]-q[0][1])*(q[1][0]-q[0][0]) == (q[1][1]-q[0][1])*(b[0]-q[0][0]) for b in q)


def run_windows(first, last):
    sets = bad = p2 = 0
    by_r, types = {}, {'C': 0, 'Z': 0}
    for number in range(first, last+1):
        pts, win, rng = window_set(number)
        V, with_p2, kinds, want = windows_drawing(pts, win, rng)
        v = verify(V, pts, want)
        sets += 1
        p2 += with_p2
        by_r[len(win)] = by_r.get(len(win), 0)+1
        for k in kinds:
            types[k] += 1
        if not v[0]:
            bad += 1
            print("set %d: %s" % (number, show(v)))
    print("Proposition 8.2: %d point sets (%s), P2 inserted in %d, windows of type C %d, of type Z %d; "
          "n+1-r links, or n+2-r with P2; rejected %d"
          % (sets, ", ".join("r=%d: %d" % x for x in sorted(by_r.items())), p2, types['C'], types['Z'], bad))
    return sets > 0 and bad == 0


def strip_points(x, k, rng):
    """k points with abscissae from x+1 on"""
    pts = []
    for _ in range(k):
        x += F(1) if not pts else F(rng.randint(1, 9), 2)
        pts.append((x, F(rng.randint(-20, 20))))
    return pts


def run_joins():
    bad = 0
    for number in range(12):
        rng = random.Random(2000+number)
        x = F(0)
        parts = []
        for _ in range(3):
            pts = strip_points(x, rng.randint(1, 9), rng)
            parts.append((general_drawing(pts, rng), pts))
            x = pts[-1][0]+2
        V, S = parts[0]
        for V2, S2 in parts[1:]:
            V, S = join(V, S, V2, S2, rng), S+S2
        bad += not verify(V, S, sum(len(q[0]) for q in parts)+8)[0]
    print("Lemma 8.1: 12 chains of three drawings, four links for every join; rejected %d" % bad)
    # Case 1: c = 13 points on a line, d' = 1 more point of the block, 4 points before and 5 points behind the block
    rng = random.Random(21)
    c, d1 = 13, 1
    xs = [F(k) for k in range(c)]
    S = [(x, F(0)) for x in xs]+[(F(5), F(4))]
    V = near_drawing(xs, [(F(5), F(4))], [], rng)
    print("Case 1 of Theorem D(ii): block of %d points with %d links: %s" % (len(S), len(V), show(verify(V, S))))

    def turn(q):                        # the line of the 13 points becomes vertical
        return (q[1], -q[0])
    V, S = [turn(q) for q in V], [turn(q) for q in S]
    lo, hi = min(v[0] for v in V), max(v[0] for v in V)
    before = [(lo-4+k, F((3*k) % 4)) for k in range(4)]
    behind = [(hi+1+k, F((7*k) % 5)) for k in range(5)]
    V, S = join(V, S, general_drawing(behind, rng), behind, rng), S+behind
    V, S = join(general_drawing(before, rng), before, V, S, rng), before+S
    n = len(S)
    bound = (c+2)+(n-c-d1+6)+8
    v = verify(V, S)
    print("with the points before and behind it: n = %d, %d links, bound (c+2)+(d-d'+6)+8 = %d: %s"
          % (n, len(V), bound, show(v)))
    return bad == 0 and v[0] and len(V) <= bound


def run_control():
    pts, win, rng = window_set(1)
    V, _, _, want = windows_drawing(pts, win, rng)
    print("point set 1:", show(verify(V, pts, want)))
    q = list(pts)
    q[2] = ((3*q[3][0]+q[4][0])/4, q[3][1])
    a = verify(V, q, want)
    print("the third point moved next to the fourth one:", show(a))
    b = verify([(V[0][0], -V[0][1])]+V[1:], pts, want)
    print("one vertex of the polygon reflected in the axis:", show(b))
    return a[0] or b[0]


if __name__ == '__main__':
    a = sys.argv[1:]
    if len(a) == 3 and a[0] == 'windows' and a[1].isdigit() and a[2].isdigit():
        finish(run_windows(int(a[1]), int(a[2])))
    if a == ['joins']:
        finish(run_joins())
    if a == ['control']:
        finish(run_control())
    sys.exit("usage: python stability.py windows FIRST LAST | joins | control")
