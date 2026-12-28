# Second program for Propositions 6.4 and 6.9. It imports none of the other files of this folder; it reads chord_lists.txt
# and polygons.txt.
#   python second_verifier.py thirteen          the 13-gon of Proposition 6.4
#   python second_verifier.py even FIRST LAST   Proposition 6.9: every even n from FIRST to LAST (16 to 60) is constructed from
#                                               chord_lists.txt and checked; the polygon in polygons.txt is checked as well
#   python second_verifier.py control           spoiled inputs; must end with FAIL
# Method: every bounded face is traced as a closed walk, and for every face and every point an exact parity test decides
# whether the point is inside the walk. The regular polygon is approximated by interval arithmetic (package mpmath).
import functools
import pathlib
import sys
from fractions import Fraction

import mpmath

FOLDER = pathlib.Path(__file__).resolve().parent
SCALE = 10**14
mpmath.iv.dps = 40


def cross(o, a, b):
    return (a[0]-o[0])*(b[1]-o[1])-(a[1]-o[1])*(b[0]-o[0])


def check(V, S):
    """V: vertices of a closed polygon, S: points. Returns 'ok' or the first fault."""
    n = len(V)
    links = [(V[i], V[(i+1) % n]) for i in range(n)]
    if len(set(V)) != n:
        return 'repeated vertex'
    if any(cross(V[i-1], V[i], V[(i+1) % n]) == 0 for i in range(n)):
        return 'straight vertex'
    on = [[(Fraction(0), a), (Fraction(1), b)] for a, b in links]
    crossings = set()
    for i in range(n):
        for j in range(i+2, n):
            if i == 0 and j == n-1:
                continue
            (a, b), (c, d) = links[i], links[j]
            s = [cross(a, b, c), cross(a, b, d), cross(c, d, a), cross(c, d, b)]
            if s[0]*s[1] > 0 or s[2]*s[3] > 0:
                continue
            if 0 in s:
                if s == [0, 0, 0, 0] and (max(a, b) < min(c, d) or max(c, d) < min(a, b)):
                    continue            # two links on one line that do not meet (points on a line are ordered as pairs)
                return 'links %d and %d touch' % (i, j)
            u, w = Fraction(s[2])/(s[2]-s[3]), Fraction(s[0])/(s[0]-s[1])
            p = (a[0]+u*(b[0]-a[0]), a[1]+u*(b[1]-a[1]))
            if p in crossings:
                return 'three links in a point'
            crossings.add(p)
            on[i].append((u, p))
            on[j].append((w, p))
    around = {}
    for pieces in on:
        walk = [p for _, p in sorted(pieces)]
        for a, b in zip(walk, walk[1:]):
            around.setdefault(a, []).append(b)
            around.setdefault(b, []).append(a)

    def upper(d):
        return d[1] > 0 or (d[1] == 0 and d[0] > 0)
    for v, nb in around.items():
        def compare(p, q):
            d, e = (p[0]-v[0], p[1]-v[1]), (q[0]-v[0], q[1]-v[1])
            if upper(d) != upper(e):
                return -1 if upper(d) else 1
            z = d[0]*e[1]-d[1]*e[0]
            return (z < 0)-(z > 0)
        nb.sort(key=functools.cmp_to_key(compare))
    seen = set()
    faces = []
    for v in around:
        for w in around[v]:
            face = []
            a, b = v, w
            while (a, b) not in seen:
                seen.add((a, b))
                face.append(a)
                nb = around[b]
                a, b = b, nb[nb.index(a)-1]
            if face and sum(p[0]*q[1]-p[1]*q[0] for p, q in zip(face, face[1:]+face[:1])) > 0:
                faces.append(face)
    if len(faces) != len(crossings)+1:
        return 'number of faces'
    for face in faces:
        inside = 0
        for p in S:
            odd = False
            for a, b in zip(face, face[1:]+face[:1]):
                if cross(a, b, p) == 0 and min(a[0], b[0]) <= p[0] <= max(a[0], b[0]) and min(a[1], b[1]) <= p[1] <= max(a[1], b[1]):
                    return 'a point on the polygon'
                if (a[1] > p[1]) != (b[1] > p[1]) and p[0] < a[0]+(p[1]-a[1])*(b[0]-a[0])/(b[1]-a[1]):
                    odd = not odd
            inside += odd
        if inside != 1:
            return 'a face with %d points' % inside
    return 'ok' if len(S) == len(faces) else '%d points, %d faces' % (len(S), len(faces))


def vertices(n):
    """rational points with denominator SCALE; interval arithmetic proves that each coordinate is wrong by less than 1/SCALE"""
    out = []
    for k in range(n):
        angle = 2*mpmath.iv.pi*k/n
        p = []
        for c in (mpmath.iv.cos(angle), mpmath.iv.sin(angle)):
            a = int(mpmath.nint(mpmath.mpf(c.a)*SCALE))
            if not (c.a*SCALE > a-1 and c.b*SCALE < a+1):
                raise ValueError('approximation')
            p.append(Fraction(a, SCALE))
        out.append(tuple(p))
    return out


def far(V, S, r):
    """is every point of S farther than r from every link? Exact."""
    for p in S:
        for a, b in zip(V, V[1:]+V[:1]):
            dx, dy = b[0]-a[0], b[1]-a[1]
            s = ((p[0]-a[0])*dx+(p[1]-a[1])*dy)/Fraction(dx*dx+dy*dy)
            s = min(max(s, 0), 1)
            if (p[0]-a[0]-s*dx)**2+(p[1]-a[1]-s*dy)**2 <= r*r:
                return False
    return True


def rows(name):
    text = (FOLDER / name).read_text(encoding='ascii')
    return [z for z in text.splitlines() if z and z[0] != '#']


def polygon_file():
    out = {}
    for z in rows('polygons.txt'):
        n, v = z.split(':')
        out[int(n)] = [tuple(Fraction(x) for x in p.split(',')) for p in v.split()]
    return out


def lists(n):
    """chords and joints for n: three chords and three joints are inserted (n-b)/6 times after the midpoint 6"""
    z = rows('chord_lists.txt')
    base = {int(z[i].split()[1]): (z[i+1], z[i+2]) for i in range(0, len(z), 3)}
    b = [m for m in base if m % 6 == n % 6][0]
    C, J = [[tuple(int(x) for x in p.split()) for p in line.split(' ', 1)[1].split(', ')] for line in base[b]]
    for _ in range((n-b)//6):
        C = [tuple(x+6 if x >= 7 else x for x in c) for c in C if c != (5, 8)]+[(5, 8), (7, 10), (9, 12), (11, 14)]
        J = [tuple(x+6 if x >= 7 else x for x in c) for c in J if c not in ((4, 7), (6, 9))]
        J += [(4, 7), (6, 9), (8, 11), (10, 13), (12, 15)]
    return C, J


def build(n, S, d1, d2):
    """polygon with n/2+1 links whose last link joins the points at d1 and d2 edge lengths behind the midpoints 0 and 2"""
    C, J = lists(n)
    mate, joint = {}, {}
    for a, b in C:
        mate[a], mate[b] = b, a
    for a, b in J:
        joint[a], joint[b] = b, a
    foot = [tuple((S[k][i]+S[(k+1) % n][i])/2 for i in (0, 1)) for k in range(n)]
    V = []
    x = mate[2]
    used = 1
    while x in joint:
        y = joint[x]
        p, q, r, s = foot[mate[x]], foot[x], foot[y], foot[mate[y]]
        t = Fraction(cross(r, s, p))/(cross(r, s, p)-cross(r, s, q))
        V.append((p[0]+t*(q[0]-p[0]), p[1]+t*(q[1]-p[1])))
        x = mate[y]
        used += 1
    if x != 0 or used != n//2:
        raise ValueError('not one curve')

    def length(p, q):
        return mpmath.sqrt(mpmath.mpf(float((p[0]-q[0])**2+(p[1]-q[1])**2)))
    for b, d in ((0, d1), (2, d2)):
        p, q = foot[mate[b]], foot[b]
        w = Fraction(int(mpmath.nint(10**6*mpmath.mpf(float(d))*length(S[0], S[1])/length(p, q))), 10**6)
        V.append((q[0]+w*(q[0]-p[0]), q[1]+w*(q[1]-p[1])))
    return V


def thirteen():
    V, S = polygon_file()[13], vertices(13)
    r, f = check(V, S), far(V, S, Fraction(5, 1000))
    print('Proposition 6.4: %d links, %d points: %s; all distances larger than 0.005: %s' % (len(V), len(S), r, f))
    return len(V) == 7 and r == 'ok' and f


def even(first, last):
    stored = polygon_file()
    values = [n for n in range(first, last+1) if n % 2 == 0]
    good = 0
    for n in values:
        S = vertices(n)
        own = 'no drawing found'
        for d1, d2 in ((a, b) for a in (4, 3, 5, 8) for b in (4, 3, 5, 8)):
            V = build(n, S, Fraction(d1, 8), Fraction(d2, 8))
            if len(V) == n//2+1 and check(V, S) == 'ok':
                own = 'ok' if far(V, S, Fraction(1, 10**4)) else 'too close'
                break
        W = stored[n]
        file = check(W, S) if len(W) == n//2+1 else 'number of links'
        f = far(W, S, Fraction(1, 10**4))
        ok = own == 'ok' and file == 'ok' and f
        good += ok
        print('n = %d, %d links: own polygon %s; polygon of polygons.txt %s; all distances larger than 0.0001: %s'
              % (n, n//2+1, own, file, f and own == 'ok'), flush=True)
    print('Proposition 6.9: %d of %d values of n' % (good, len(values)))
    return good == len(values) > 0


def control():
    V, S = polygon_file()[13], vertices(13)
    a = check(V[:1]+[(Fraction(-3, 10), Fraction(1, 2))]+V[2:], S)
    print('13-gon, second vertex moved to (-0.3,0.5): %s' % a)
    S = vertices(28)
    b = check(build(28, S, Fraction(40), Fraction(3, 8)), S)
    print('n = 28, last link too far away: %s' % b)
    return 'ok' in (a, b)


if __name__ == '__main__':
    arg = sys.argv[1:]
    if arg == ['thirteen']:
        result = thirteen()
    elif len(arg) == 3 and arg[0] == 'even' and arg[1].isdigit() and arg[2].isdigit():
        result = even(int(arg[1]), int(arg[2]))
    elif arg == ['control']:
        result = control()
    else:
        sys.exit('usage: python second_verifier.py thirteen | even FIRST LAST | control')
    print('PASS' if result else 'FAIL')
    sys.exit(0 if result else 1)
