# Layouts (Section 3): the layouts of Tables 1 and 2 are read from gj61-links.tex and checked. Also used as a module.
#   python layouts.py tables    conditions (L1) to (L4), (E), signs, trees, gluing (Lemma 3.5, Table 2)
#   python layouts.py wedges    exact intersection of the wedges of realizations (Lemma 3.2, Tables 1 and 2)
#   python layouts.py control   P5 with two sizes exchanged; must end with FAIL
import itertools
import os
import random
import re
import sys
from drawing import F, orient, finish

TEX = os.path.join(os.path.dirname(os.path.abspath(__file__)), "gj61-links.tex")


class Layout:
    """n items; U, D: matchings; order: the low items by falling size; sign: the signs of the slopes as printed
    (item -> +1 or -1); ends: pairs (start, finish) of ends that belong together"""

    def __init__(self, n, U, D, order, sign=None, ends=()):
        self.n = n
        self.U = [tuple(sorted(p)) for p in U]
        self.D = [tuple(sorted(p)) for p in D]
        self.order = list(order)
        self.sign = dict(sign or {})
        self.ends = list(ends)

    def rank(self):
        return {x: i for i, x in enumerate(self.order)}

    def mirror(self):
        return Layout(self.n, self.D, self.U, self.order, {k: -v for k, v in self.sign.items()}, self.ends)

    def low(self, p):
        r = self.rank()
        return p[0] in r or p[1] in r

    def leader(self, p):
        r = self.rank()
        return min(p, key=lambda x: r.get(x, 10**9))

    @staticmethod
    def partners(M):
        return {a: b for p in M for a, b in (p, p[::-1])}

    def rules(self):
        """signs prescribed by the leaders; raises ValueError if (L1) fails"""
        sg = {}
        for M, up in ((self.U, 1), (self.D, -1)):
            for p in M:
                if not self.low(p):
                    continue
                x = self.leader(p)
                v = up*(1 if p[0]+p[1]-x > x else -1)
                if sg.get(x, v) != v:
                    raise ValueError("(L1) fails at item %d" % x)
                sg[x] = v
        return sg

    def check(self):
        """raises ValueError if the feet do not fit or one of (L1) to (L4) fails"""
        self.rules()
        r = self.rank()
        verticals = set(range(self.n))-{x for e in self.ends for x in e}
        pu, pd = self.partners(self.U), self.partners(self.D)
        if len(pu) != 2*len(self.U) or len(pd) != 2*len(self.D):
            raise ValueError("matching")
        if any(v not in pu or v not in pd for v in verticals) or any((x in pu) == (x in pd) for e in self.ends for x in e):
            raise ValueError("feet")
        for M in (self.U, self.D):
            for p, q in itertools.permutations(M, 2):
                if self.low(p) and self.low(q) and q[0] < p[0] and p[1] < q[1]:
                    if not r.get(self.leader(p), 10**9) < r.get(self.leader(q), 10**9):
                        raise ValueError("(L2) fails")
            for p in M:
                if not self.low(p):
                    if p[1] != p[0]+1 or p[0] not in verticals or p[1] not in verticals:
                        raise ValueError("(L4) fails")
                    if sum(1 for q in M if self.low(q) and q[0] < p[0] and p[1] < q[1]) != 1:
                        raise ValueError("(L4) fails")
        if len(self.cycle()) != self.n:
            raise ValueError("(L3) fails")

    def cycle(self):
        """the items in the order of the closed curve that starts at item 0, with the side by which each is left"""
        pu, pd = self.partners(self.U), self.partners(self.D)
        other = {}
        for a, b in self.ends:
            other[a] = b
            other[b] = a
        out = []
        start = (0, 'U' if 0 in pu else 'D')
        i, side = start
        while True:
            out.append((i, side))
            j = (pu if side == 'U' else pd)[i]
            if j in other:
                out.append((j, None))
                j = other[j]
                side = 'U' if j in pu else 'D'
            else:
                side = 'D' if side == 'U' else 'U'
            i = j
            if (i, side) == start or len(out) > 3*self.n:
                return out

    def graph(self, M):
        """crossing graph of M: is it a forest, and the sorted feet of its components"""
        L = [p for p in M if self.low(p)]
        parent = {p: p for p in L}

        def find(x):
            while parent[x] != x:
                x = parent[x]
            return x
        forest = True
        for p, q in itertools.combinations(L, 2):
            if linked(p, q):
                a, b = find(p), find(q)
                if a == b:
                    forest = False
                parent[a] = b
        comps = {}
        for p in L:
            comps.setdefault(find(p), []).extend(p)
        return forest, sorted(sorted(c) for c in comps.values())

    def first_ok(self):
        """the first item is a vertical that has low pairs only and satisfies (E)"""
        if any(0 in e for e in self.ends):
            return False
        for M in (self.U, self.D):
            e = self.partners(M)[0]
            if not self.low((0, e)) or any(self.low(p) and 0 < p[0] and p[1] < e for p in M):
                return False
        return True

    def last_ok(self):
        """the last item is a vertical and upright and has low partners"""
        w = self.n-1
        if any(w in e for e in self.ends) or w in self.rank():
            return False
        return self.low((self.partners(self.U)[w], w)) and self.low((self.partners(self.D)[w], w))


def linked(p, q):
    return p[0] < q[0] < p[1] < q[1] or q[0] < p[0] < q[1] < p[1]


def glue(A, B):
    """A*B of Lemma 3.4"""
    if not (A.last_ok() and B.first_ok()):
        raise ValueError("cannot be glued")
    w = A.n-1

    def f(x):
        return x-1+w
    new = []
    for MA, MB in ((A.U, B.U), (A.D, B.D)):
        a, e = A.partners(MA)[w], B.partners(MB)[0]
        new.append([p for p in MA if w not in p]+[(f(p[0]), f(p[1])) for p in MB if 0 not in p]+[(a, f(e))])
    order = A.order+[f(x) for x in B.order if x != 0]
    sign = {k: v for k, v in A.sign.items() if k != w}
    sign.update({f(k): v for k, v in B.sign.items() if k != 0})
    return Layout(A.n+B.n-2, new[0], new[1], order, sign, A.ends+[(f(a), f(b)) for a, b in B.ends])


def chain(*L):
    r = L[0]
    for x in L[1:]:
        r = glue(r, x)
    return r


def slopes(L, t, rng, up=None, big=F(1)):
    """slopes as before Lemma 3.2, with R = 16w/g; up: slopes of upright items; big: least size of a low slope"""
    up = up or {}
    g = min(b-a for a, b in zip(t, t[1:]))
    R = 16*(t[-1]-t[0])/g
    rank = L.rank()
    m = {i: F(up.get(i, 0)) for i in range(L.n) if i not in rank}
    sg = L.rules()
    cur = max([big]+[R*abs(x) for x in m.values()])
    for x in reversed(L.order):
        m[x] = sg.get(x, rng.choice((1, -1)))*cur
        cur *= R
    return m


def apex(t, m, i, j):
    y = (t[j]-t[i])/(m[i]-m[j])
    return (t[i]+m[i]*y, y)


def polygon(L, t, m, mid=None):
    """vertices of the polygon that belongs to the layout; mid[(s, f)]: inner vertices of the strand from start s to finish f"""
    pu, pd = L.partners(L.U), L.partners(L.D)
    V = []
    for i, side in L.cycle():
        if side is None:                # a strand, entered at i
            for e in L.ends:
                if i in e:
                    V += list(mid[e]) if i == e[0] else list(mid[e])[::-1]
        else:
            p = apex(t, m, i, (pu if side == 'U' else pd)[i])
            if (p[1] > 0) != (side == 'U'):
                raise ValueError("apex on the wrong side")
            V.append(p)
    return V


def place(xs, skip, K):
    """t_0 < ... < t_{K-1} such that every interval (t_i, t_{i+1}) contains one of the points xs, except those with i in skip"""
    groups = [[0]]
    for i in range(1, K):
        if i-1 in skip:
            groups[-1].append(i)
        else:
            groups.append([i])
    if len(groups) != len(xs)+1:
        raise ValueError("wrong number of points")
    ext = [xs[0]-F(1, 2)]+list(xs)+[xs[-1]+F(1, 2)]
    t = [None]*K
    for q, gr in enumerate(groups):
        for a, i in enumerate(gr):
            t[i] = ext[q]+(ext[q+1]-ext[q])*F(a+1, len(gr)+1)
    return t


def tables():
    """the layouts printed in gj61-links.tex: Table 1 as name -> (layout, p), Table 2 as (type, a, b) -> layout"""
    def digit(c):
        return int(c) if c.isdigit() else {'x': 10, 'y': 11, 'z': 12}[c]

    def pairs(s):
        return [(digit(p[0]), digit(p[1])) for p in re.findall(r'[0-9xyz]{2}', s)]

    def sizes(s):
        it = re.findall(r'(\\bar\s*)?([0-9xyz])', s)
        return [digit(x) for _, x in it], {digit(x): -1 if bar else 1 for bar, x in it}
    small, strands = {}, {}
    kind = None
    with open(TEX, encoding='utf8') as f:
        lines = f.read().splitlines()
    for line in lines:
        m = re.match(r'\$([PG])(?:_(\d))?\$ & \$(\d+)\$ & \$(.*?)\$ & \$(.*?)\$ & \$(.*?)\$ & \$(\d)\$', line)
        if m:
            o, s = sizes(m[6])
            small[m[1]+(m[2] or '')] = (Layout(int(m[3]), pairs(m[4]), pairs(m[5]), o, s), int(m[7]))
        if '$Z(a,b)$: start' in line:
            kind = 'Z'
        if '$C(a,b)$: start' in line:
            kind = 'C'
        m = re.match(r'\$(\d),(\d)\$ & \$(.*?)\$ & \$(.*?)\$ & \$(.*?)\$', line)
        if m and kind:
            a, b = int(m[1]), int(m[2])
            o, s = sizes(m[5])
            strands[(kind, a, b)] = Layout(a+b+5, pairs(m[3]), pairs(m[4]), o, s, [(a, a+4)])
    return small, strands


def name(k):
    return k if isinstance(k, str) else "%s(%d,%d)" % k


def faults(L, p):
    """list of the conditions that fail for a printed layout whose crossing graph of U should have p components"""
    out = []
    try:
        L.check()
    except ValueError as e:
        out.append(str(e))
    try:
        r = L.rules()
        if any(L.sign.get(i) != r[i] for i in r):
            out.append("a printed sign is wrong")
    except ValueError:
        pass
    fu, cu = L.graph(L.U)
    fd, cd = L.graph(L.D)
    if not (fu and fd and len(cd) == 1 and len(cu) == p):
        out.append("crossing graphs")
    if any(c != list(range(c[0], c[0]+len(c))) for c in cu) and all(L.low(q) for q in L.U) and not L.ends:
        out.append("a component of U is not consecutive")
    return out


def run_tables():
    small, strands = tables()
    ok = sorted(small) == ['G', 'P2', 'P4', 'P5', 'P7']
    for k in sorted(small):
        L, p = small[k]
        bad = faults(L, p)
        upright = [i for i in range(L.n) if i not in L.rank()]
        ok &= not bad and upright == ([5, 6, 7] if k == 'G' else [L.n-1])
        print("Table 1, %s: %d items, upright items %s, components of U: %d; %s"
              % (k, L.n, upright, p, "; ".join(bad) or "all conditions hold"))
    need = {('Z', a, b) for a in range(5) for b in range(5) if (a+b) % 2 == 0 and a+b}
    need |= {('C', a, b) for a in range(5) for b in range(5) if (a+b) % 2}
    complete = need == set(strands)
    good = 0
    for k in sorted(strands):
        L = strands[k]
        kind, a, b = k
        bad = faults(L, 1)
        pu = L.partners(L.U)
        if ((a in pu), (a+4 in pu)) != ((False, True) if kind == 'Z' else (True, True)):
            bad.append("sides of the ends")
        if a and not L.first_ok():
            bad.append("(E)")
        upright = [i for i in range(L.n) if i not in L.rank()]
        if upright != ([L.n-1] if b else []) or (b and not L.last_ok()):
            bad.append("upright items")
        if bad:
            print("Table 2, %s: %s" % (name(k), "; ".join(bad)))
        good += not bad
    print("Table 2: %d layouts, all pairs (a,b) with 0 <= a,b <= 4 present: %s; all conditions hold for %d"
          % (len(strands), complete, good))
    ok &= complete and good == 24
    # Lemma 3.5, last sentence
    P = {k: v[0] for k, v in small.items()}
    parts = {'P2': P['P2'], 'P5': P['P5'], 'P7': P['P7'], 'G': P['G'], "P5'": P['P5'].mirror(), "G'": P['G'].mirror()}
    n = 0
    for (x, A), (y, B) in itertools.product(parts.items(), repeat=2):
        L = glue(A, B)
        L.check()
        fu, cu = L.graph(L.U)
        fd, cd = L.graph(L.D)
        want = len(A.graph(A.U)[1])+len(B.graph(B.U)[1])-1
        if fu and fd and len(cd) == 1 and len(cu) == want and L.first_ok() and L.last_ok():
            n += 1
    print("Lemma 3.5: products of two of P2, P5, P7, G, P5', G' that are layouts with the right crossing graphs, "
          "and can be glued again at both ends: %d of 36" % n)
    return ok and n == 36


def wedge(t, m, i, j):
    a = apex(t, m, i, j)
    return [((t[i], F(0)), a), ((t[j], F(0)), a)]


def crossings(A, B):
    c = 0
    for p, q in A:
        for r, s in B:
            a, b = orient(p, q, r)*orient(p, q, s), orient(r, s, p)*orient(r, s, q)
            if a < 0 and b < 0:
                c += 1
            elif a <= 0 and b <= 0:
                return -1
    return c


def realization_ok(L, rng, signs=None):
    """random feet, slopes as before Lemma 3.2; are all wedges on their sides, and does every pair of wedges cross as
    often as Lemma 3.2 says? signs: signs to be used in place of the rule. Returns the answer and the number of pairs."""
    t = [F(0)]
    for _ in range(L.n-1):
        t.append(t[-1]+F(rng.randint(1, 60), rng.randint(1, 6)))
    up = {}
    for M, s in ((L.U, 1), (L.D, -1)):
        for i, j in M:
            if not L.low((i, j)):       # a needle that is higher than all low wedges
                up[i], up[j] = s*F(1, 1000), -s*F(1, 1000)
    if signs is None:
        m = slopes(L, t, rng, up, big=F(10**6))
    else:
        m = {i: F(0) for i in range(L.n) if i not in L.rank()}
        cur = F(1)
        for x in reversed(L.order):
            m[x] = signs[x]*cur
            cur *= 16*(t[-1]-t[0])/min(b-a for a, b in zip(t, t[1:]))
    n = 0
    for M, side in ((L.U, 1), (L.D, -1)):
        W = {p: wedge(t, m, *p) for p in M}
        if any(w[0][1][1]*side <= 0 for w in W.values()):
            return False, n
        for p, q in itertools.combinations(M, 2):
            if L.low(p) and L.low(q):
                want = int(linked(p, q))
            else:
                a, b = (p, q) if L.low(p) else (q, p)
                want = 2*int(a[0] < b[0] and b[1] < a[1])
            n += 1
            if crossings(W[p], W[q]) != want:
                return False, n
    return True, n


def run_wedges():
    small, strands = tables()
    rng = random.Random(3)
    ok = True
    pairs = done = 0
    for k, L in [(k, v[0]) for k, v in sorted(small.items())]+sorted(strands.items()):
        for M in (L, L.mirror()):
            for _ in range(5):
                good, n = realization_ok(M, rng)
                if not good:
                    print("%s: a pair of wedges does not cross as it should" % name(k))
                ok &= good
                pairs += n
                done += 1
    print("Tables 1 and 2: %d layouts and their mirror images, 5 realizations each: %d realizations, %d pairs of wedges, "
          "all crossing numbers as in Lemma 3.2: %s" % (len(small)+len(strands), done, pairs, ok))
    # Lemma 3.2 for two pairs in arbitrary position
    rng = random.Random(7)
    count = 0
    bad = 0
    for _ in range(6000):
        n = rng.randint(4, 8)
        t = [F(rng.randint(0, 5))]
        for _ in range(n-1):
            t.append(t[-1]+F(rng.randint(1, 60), rng.randint(1, 6)))
        i, j, k, h = rng.sample(range(n), 4)
        p, q = tuple(sorted((i, j))), tuple(sorted((k, h)))
        order = rng.sample([i, j, k, h], 4)
        r = {x: a for a, x in enumerate(order)}
        lp, lq = min(p, key=r.get), min(q, key=r.get)
        if (p[0] < q[0] and q[1] < p[1] and r[lq] > r[lp]) or (q[0] < p[0] and p[1] < q[1] and r[lp] > r[lq]):
            continue                    # (L2) fails
        R = 16*(t[-1]-t[0])/min(b-a for a, b in zip(t, t[1:]))
        m = {}
        cur = F(1)
        for x in reversed(order):
            s = rng.choice((1, -1))
            for lead, pair in ((lp, p), (lq, q)):
                if x == lead:
                    s = 1 if pair[0]+pair[1]-x > x else -1
            m[x] = s*cur
            cur *= R
        A, B = wedge(t, m, *p), wedge(t, m, *q)
        count += 1
        bad += A[0][1][1] <= 0 or B[0][1][1] <= 0 or crossings(A, B) != int(linked(p, q))
    print("Lemma 3.2: %d random pairs of low wedges with R = 16w/g, violations %d" % (count, bad))
    return ok and bad == 0


def run_control():
    small, _ = tables()
    L = small['P5'][0]
    o = L.order
    B = Layout(6, L.U, L.D, [o[1], o[0]]+o[2:], L.sign)
    bad = faults(B, 1)
    print("P5 with the sizes of items %d and %d exchanged: %s" % (o[0], o[1], "; ".join(bad) or "all conditions hold"))
    good, _ = realization_ok(B, random.Random(3), signs=L.sign)
    print("realization with these sizes: all crossing numbers as in Lemma 3.2: %s" % good)
    return not bad and good


if __name__ == '__main__':
    runs = {'tables': run_tables, 'wedges': run_wedges, 'control': run_control}
    if len(sys.argv) != 2 or sys.argv[1] not in runs:
        sys.exit("usage: python layouts.py tables | wedges | control")
    finish(runs[sys.argv[1]]())
