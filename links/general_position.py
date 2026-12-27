# Theorem C: the diagrams of Section 7 are built, closed to unions of at most three polygons and verified.
#   python general_position.py sets FIRST LAST   both statements, for the point sets with the numbers FIRST to LAST
#   python general_position.py one FIRST LAST    the same, then carried to one polygon by Lemmas 7.1 and 7.2
#   python general_position.py eight             Lemma 7.5 on random sets of eight points
#   python general_position.py control           spoiled inputs; must end with FAIL
import itertools
import random
import sys
from drawing import F, orient, verify, show, finish
from surgery import add_point, reconnect


def line_through(a, b):
    s = (b[1]-a[1])/(b[0]-a[0])
    return s, a[1]-s*a[0]


def at(line, x):
    return line[0]*x+line[1]


def side(line, p):
    d = p[1]-at(line, p[0])
    return (d > 0)-(d < 0)


def move(a, b, good):
    """a line close to the line ab, moved at a and at b, that satisfies good"""
    e = F(1, 100)
    while e > F(1, 10**14):
        for s, r in ((1, 1), (1, -1), (-1, 1), (-1, -1)):
            line = line_through((a[0], a[1]+s*e), (b[0], b[1]+r*e))
            if good(line):
                return line
        e /= 7
    raise ValueError("no line close to ab")


def eight(q, avoid):
    """Lemma 7.5 for the points q, with lines that contain no point of avoid: ('a', i, [line], []) or
    ('b', 1, [l, l'], [bend])"""
    def separates(line, i):
        return side(line, q[i])*side(line, q[i+1]) == -1

    def clean(line):
        return all(side(line, p) for p in avoid)
    for i in range(3):
        six = q[i:i+6]
        for a, b in itertools.combinations(six, 2):
            line = line_through(a, b)
            if all(side(line, six[k])*side(line, six[k+1]) <= 0 for k in (0, 2, 4)):
                m = move(a, b, lambda x: clean(x) and all(separates(x, i+k) for k in (0, 2, 4)))
                return 'a', i+1, [m], []
    l1 = move(q[0], q[3], lambda x: clean(x) and separates(x, 0) and separates(x, 2))
    l2 = move(q[4], q[6], lambda x: clean(x) and separates(x, 4) and separates(x, 6))
    x = (l2[1]-l1[1])/(l1[0]-l2[0])
    if not q[3][0] < x < q[4][0]:
        raise ValueError("Lemma 7.5: the bend is not between q4 and q5")
    return 'b', 1, [l1, l2], [(x, at(l1, x))]


class Diagram:
    """the strands in the order of their ends: ('b', x) broken vertical, ('v', x) vertical, ('s', x, side, strand) start
    and ('f', x, side, strand) finish of a bent strand; side 1 is the upper boundary of the strip"""

    def __init__(self, pts):
        self.pts = pts
        self.n = len(pts)
        self.events = []
        self.strand = None
        self.line = None
        self.cases = {}

    def p(self, i):
        return self.pts[i-1]

    def x(self, i, f):
        """abscissa in the gap between p_i and p_{i+1}, at the fraction f"""
        a = self.p(i)[0] if i >= 1 else self.p(1)[0]-1
        b = self.p(i+1)[0] if i < self.n else self.p(self.n)[0]+1
        return a+(b-a)*F(f)

    def count(self, case):
        self.cases[case] = self.cases.get(case, 0)+1

    def vertical(self, i, f=F(3, 4), broken=False):
        self.events.append(('b' if broken else 'v', self.x(i, f), None, None))

    def start(self, x, s, line):
        self.strand = {'s': x, 'first': line, 'mid': []}
        self.events.append(('s', x, s, self.strand))
        self.line = line

    def finish(self, x, s):
        self.strand.update(f=x, last=self.line)
        self.events.append(('f', x, s, self.strand))

    def steep(self, x1, x2, line):
        self.strand['mid'] += [(x1, at(self.line, x1)), (x2, at(line, x2))]
        self.line = line

    def pairs(self, base, w, s, lines, bends):
        for a in range(s):
            self.vertical(base+w+2*a+2)
        self.strand['mid'] += bends
        self.line = lines[-1]

    def new_strand(self, base, w, line):
        q = self.p(base+w)
        self.start(self.x(base+w-1, F(9, 10)), side(line, q), line)
        self.vertical(base+w)

    def first_block(self, base, w, s, lines, bends):
        for i in range(1, w):
            self.vertical(base+i-1)
        self.new_strand(base, w, lines[0])
        self.pairs(base, w, s, lines, bends)
        self.count('first')

    def block(self, base, w, s, lines, bends):
        """Lemma 7.4; the points p_1, ... of the lemma are the points base+1, ..."""
        old, new = self.line, lines[0]
        p1, p2 = self.p(base+1), self.p(base+2)
        if w >= 3:
            self.finish(self.x(base+1, F(1, 10)), side(old, p1))
            for i in range(2, w-1):
                self.vertical(base+i)
            self.new_strand(base, w, new)
            self.count('iv')
        elif side(old, p1) != side(old, p2):
            self.steep(self.x(base+2, F(1, 4)), self.x(base+2, F(1, 2)), new)
            self.vertical(base+2)
            self.count('i')
        elif side(new, p2) != side(old, p2):
            self.steep(self.x(base+1, F(1, 3)), self.x(base+1, F(2, 3)), new)
            self.vertical(base+2)
            self.count('ii')
        else:
            e = F(1, 10)
            while True:
                a, b = self.x(base+1, 1-e), self.x(base+2, e)
                if (at(old, a)-at(new, a))*(at(old, b)-at(new, b)) > 0:
                    break
                e /= 5
            present, s2 = self.strand, side(old, p2)
            self.start(a, s2, new)
            coming = self.strand
            self.strand, self.line = present, old
            self.finish(b, s2)
            self.strand, self.line = coming, new
            self.count('iii')
        self.pairs(base, w, s, lines, bends)


def close_up(events, mu):
    """Lemma 7.3: the ends open and close wedges by the rule of the proof. Returns the polygons, or None if the numbers of
    open wedges before the last two broken verticals are not (2,2)."""
    opened = {1: [], -1: []}
    wedges = []
    parent = {}
    sign = {}                           # end (event, side) -> +1 opening, -1 closing

    def root(w):
        while parent[w] != w:
            w = parent[w]
        return w

    def open_end(e, s):
        w = len(wedges)
        wedges.append([(e, s), None])
        parent[w] = w
        opened[s].append(w)
        sign[(e, s)] = 1

    def close_end(e, s, last=False):
        O = opened[s]
        if not O or (len(O) < 2 and not last):
            raise ValueError("Lemma 7.3: too few open wedges")
        if len(O) == 1 or any(root(v) == root(O[-1]) for v in O[:-1]):
            w = O.pop()
        else:                           # one crossing with the newest open wedge
            w = O.pop(-2)
            parent[root(w)] = root(O[-1])
        wedges[w][1] = (e, s)
        sign[(e, s)] = -1
    n = len(events)
    starts = 0
    finishes = sum(ev[0] == 'f' for ev in events)
    for e, (kind, _, s, _) in enumerate(events):
        if e == n-2 and (len(opened[1]), len(opened[-1])) != (2, 2):
            return None
        if kind == 'b':
            for s2 in (1, -1):
                if e < 2:
                    open_end(e, s2)
                else:
                    close_end(e, s2, True)
        elif kind == 'v':
            s2 = 1 if len(opened[1]) >= len(opened[-1]) else -1
            close_end(e, s2)
            open_end(e, -s2)
        elif kind == 's':
            starts += 1
            if starts == 1:
                open_end(e, s)
            else:
                close_end(e, s)
        else:
            finishes -= 1
            if finishes == 0:
                close_end(e, s)
            else:
                open_end(e, s)
    if opened[1] or opened[-1]:
        raise ValueError("Lemma 7.3: open wedges are left")
    # the lines of the ends: x = t + slope*y; an opening end leans to the right when we go away from the strip
    slope = {end: sg*end[1]*mu for end, sg in sign.items()}
    t = {end: events[end[0]][1] for end in sign}
    partner = {}
    for a, b in wedges:
        partner[a] = b
        partner[b] = a
    other = {}                          # end -> the other end of its strand and the corners between them
    begin = {}
    for e, (kind, x, s, strand) in enumerate(events):
        if kind in 'bv':
            corner = [(x, F(0))] if kind == 'b' else []
            other[(e, 1)] = ((e, -1), corner)
            other[(e, -1)] = ((e, 1), corner)
            if kind == 'v' and slope[(e, 1)] != slope[(e, -1)]:
                raise ValueError("a vertical is not one segment")
        elif kind == 's':
            begin[id(strand)] = (e, s)
    for e, (kind, x, s, strand) in enumerate(events):
        if kind == 'f':
            a, b = begin[id(strand)], (e, s)
            corners = []
            for end, line in ((a, strand['first']), (b, strand['last'])):
                y = at(line, t[end])/(1-line[0]*slope[end])
                corners.append((t[end]+slope[end]*y, y))
            mid = [corners[0]]+strand['mid']+[corners[1]]
            other[a] = (b, mid)
            other[b] = (a, mid[::-1])
    polys = []
    left = set(sign)
    while left:
        first = cur = min(left)
        V = []
        while True:
            q = partner[cur]
            left -= {cur, q}
            y = (t[q]-t[cur])/(slope[cur]-slope[q])
            if (y > 0) != (cur[1] == 1):
                raise ValueError("an apex is on the wrong side")
            V.append((t[cur]+slope[cur]*y, y))
            cur, mid = other[q]
            V += mid
            if cur == first:
                break
        polys.append(V)
    return polys


def draw(pts, groups=None):
    """the proof of Theorem C up to Lemma 7.3. groups None: first statement; otherwise the places of the first points of the
    groups of ten, counted from 0. Returns the polygons, the points that they draw, the number of links by (2), the
    number of blocks, and the cases that occur in Lemma 7.5 and in Lemma 7.4."""
    n = len(pts)
    d = Diagram(pts)
    d.vertical(0, F(1, 2), True)
    d.vertical(1, F(1, 2), True)
    base = 2
    N = 0
    kinds = {}
    todo = None if groups is None else groups[1:-1]
    while (n-base >= 15) if todo is None else todo:
        g = base if todo is None else todo.pop(0)
        kind, i, lines, bends = eight(pts[g+2:g+10], pts)
        kinds[kind+str(i)] = kinds.get(kind+str(i), 0)+1
        w, s = (g-base)+i+1, 3 if kind == 'a' else 4
        (d.first_block if N == 0 else d.block)(base, w, s, lines, bends)
        base += w+2*s
        N += 1
    if n-base < 5:
        raise ValueError("fewer than five points are left")
    d.finish(d.x(base+1, F(1, 10)), side(d.line, d.p(base+1)))
    for j in range(base+2, n+1):
        d.vertical(j, F(1, 2), j >= n-1)
    ev = d.events
    places = [e[1] for e in ev]
    if places != sorted(places):
        raise ValueError("order of the strands")
    every = sorted(places+[p[0] for p in pts])
    gap = min(b-a for a, b in zip(every, every[1:]))
    strands = [e[3] for e in ev if e[0] == 's']
    H = 1+max([abs(p[1]) for p in pts]+[abs(c[1]) for z in strands for c in z['mid']]
              + [abs(at(line, x)) for z in strands for line in (z['first'], z['last']) for x in (z['s'], z['f'])])
    mu = gap/(10**6*H)
    polys = close_up(ev, mu)
    links = n+5-2*N
    if polys is None:                   # leave out the last point and the last vertical
        if ev[-3][0] != 'v':
            raise ValueError("no vertical before the last two broken ones")
        polys = close_up(ev[:-3]+[('b',)+ev[-3][1:], ('b',)+ev[-2][1:]], mu)
        if polys is None:
            raise ValueError("Lemma 7.3")
        pts = pts[:-1]
        links -= 1
    return polys, pts, links, N, kinds, d.cases


BUMP = (3, 4, 12, 12, 11, 9, 1, 3)      # the ordinates of Figure 6


def random_points(n, kind, rng):
    """n points with increasing abscissae such that no ten consecutive ones contain three on a line"""
    while True:
        if kind == 'figure 6':          # repeated and disturbed
            shift = rng.randint(0, 9)
            P = [(F(2*i)+F(rng.randint(-9, 9), 50), BUMP[(i+shift) % 10 % 8]+F(rng.randint(-99, 99), 997)) for i in range(n)]
        else:
            xs = [F(0)]
            for _ in range(n-1):
                xs.append(xs[-1]+F(rng.randint(1, 9), rng.randint(1, 4)))
            if kind == 'random':
                P = [(x, F(rng.randint(-999, 999), 37)) for x in xs]
            else:
                P = [(x, x*x/20+F(rng.randint(-9, 9), 10**4)) for x in xs]
        if all(orient(*t) for i in range(n) for t in itertools.combinations(P[i:i+10], 3)):
            return P


def point_set(number, rng):
    """every fourth set is for the second statement: r = 3 or 4 groups of ten, points of a line between them"""
    if number % 4:
        n = rng.randint(17, 60)
        return random_points(n, rng.choice(('random', 'parabola', 'figure 6', 'figure 6')), rng), None
    P, groups = [], []
    x = F(0)

    def loose():
        nonlocal x
        for _ in range(rng.randint(0, 6)):
            x += rng.randint(1, 5)
            P.append((x, F(0)))
    for _ in range(rng.randint(3, 4)):
        loose()
        groups.append(len(P))
        x += 1
        Q = random_points(10, rng.choice(('random', 'parabola')), rng)
        P.extend((x+q[0], q[1]) for q in Q)
        x += Q[-1][0]
    loose()
    return P, groups


def add(a, b):
    for k, v in b.items():
        a[k] = a.get(k, 0)+v


def table(d):
    return ", ".join("%s: %d" % x for x in sorted(d.items()))


def run_sets(first, last, one):
    sets = [0, 0]
    bad = out = 0
    K, C, polygons = {}, {}, {}
    worst = None
    for number in range(first, last+1):
        rng = random.Random(3000+number)
        P, groups = point_set(number, rng)
        n = len(P)
        polys, S, links, N, kinds, cases = draw(P, groups)
        v = verify(polys, S, links)
        if (groups is None and 10*N < n-16) or (groups is not None and N != len(groups)-2) or len(polys) > 3:
            v = False, "number of blocks or polygons"
        if v[0] and one:
            V, T = reconnect(polys, S)
            for q in P:
                if q not in T:
                    V = add_point(V, T, q, rng)
                    T.append(q)
            v = verify(V, P)
            bound = F(4*n, 5)+24 if groups is None else n-2*len(groups)+24
            if v[0] and len(V) > bound:
                v = False, "too many links"
            worst = max(len(V)-bound, len(V)-bound if worst is None else worst)
        sets[groups is not None] += 1
        out += len(P)-len(S)
        add(K, kinds)
        add(C, cases)
        add(polygons, {len(polys): 1})
        if not v[0]:
            bad += 1
            print("set %d: %s" % (number, show(v)))
    print("Theorem C: %d point sets for the first statement, %d for the second; rejected %d" % (sets[0], sets[1], bad))
    print("cases of Lemma 7.5 (with i): %s" % table(K))
    print("cases of Lemma 7.4: %s" % table(C))
    print("polygons in the union: %s; last point left out in %d sets" % (table(polygons), out))
    if one:
        print("carried to one polygon; links minus the bound of the theorem: at most %s" % worst)
    return sum(sets) > 0 and bad == 0


def run_eight():
    rng = random.Random(3)
    a = b = bad = 0
    for k in range(4000):
        if k % 2:
            P = [(F(2*i), F(y)+F(rng.randint(-150, 150), 101)) for i, y in enumerate(BUMP)]
        else:
            P = [(F(i), F(rng.randint(-999, 999))) for i in range(8)]
        if not all(orient(*t) for t in itertools.combinations(P, 3)):
            continue
        kind, i, lines, bends = eight(P, P)
        if kind == 'a':
            a += 1
            good = all(side(lines[0], P[i-1+j])*side(lines[0], P[i+j]) == -1 for j in (0, 2, 4))
        else:
            b += 1
            good = all(side(lines[j > 3], P[j])*side(lines[j > 3], P[j+1]) == -1 for j in (0, 2, 4, 6))
        bad += not good
    print("Lemma 7.5: %d random sets of eight points, (a) in %d, only (b) in %d, failures %d" % (a+b, a, b, bad))
    return bad == 0 and b > 0


def run_control():
    rng = random.Random(3001)
    P, _ = point_set(1, rng)
    polys, S, links, *_ = draw(P)
    print("point set 1:", show(verify(polys, S, links)))
    a = verify(polys, [S[1]]+S[1:], links)
    print("the first point moved to the second one:", show(a))
    b = verify(polys, S[:3]+[(S[3][0], S[3][1]+10**12)]+S[4:], links)
    print("the fourth point moved far up:", show(b))
    V = polys[0]
    c = verify([[V[0]]+[(V[1][0]+100, V[1][1])]+V[2:]]+polys[1:], S, links)
    print("one vertex moved:", show(c))
    return a[0] or b[0] or c[0]


if __name__ == '__main__':
    a = sys.argv[1:]
    if len(a) == 3 and a[0] in ('sets', 'one') and a[1].isdigit() and a[2].isdigit():
        finish(run_sets(int(a[1]), int(a[2]), a[0] == 'one'))
    if a == ['eight']:
        finish(run_eight())
    if a == ['control']:
        finish(run_control())
    sys.exit("usage: python general_position.py sets FIRST LAST | one FIRST LAST | eight | control")
