# Propositions 6.4 and 6.9: the explicit drawings for regular polygons in polygons.txt.
#   python regular_polygons.py thirteen          the 13-gon of Proposition 6.4
#   python regular_polygons.py even FIRST LAST   Proposition 6.9: every even n from FIRST to LAST (16 to 60) is constructed from
#                                                chord_lists.txt, compared with polygons.txt and verified
#   python regular_polygons.py write             construct the drawings for 16 to 60 and write polygons.txt again
#   python regular_polygons.py control           spoiled inputs; must end with FAIL
# The verifier works with rational points at distance less than 10^-12 from the vertices of the regular polygon. If the
# least distance of these points from the drawing is larger, the drawing is one for the regular polygon itself.
import math
import os
import re
import sys
from drawing import F, distance2, regular, verify, show, finish

HERE = os.path.dirname(os.path.abspath(__file__))
D = 10**13                              # the points of regular(n, D) are within 10^-13 of the vertices
STUBS = [F(k, 8) for k in (4, 3, 5, 8)]


def stored():
    """polygons.txt: n -> list of vertices"""
    out = {}
    with open(os.path.join(HERE, "polygons.txt"), encoding="ascii") as f:
        for line in f:
            if line.strip() and not line.startswith("#"):
                n, rest = line.split(":")
                out[int(n)] = [tuple(F(x) for x in v.split(",")) for v in rest.split()]
    return out


def chord_lists():
    """chord_lists.txt: n -> (chords, joints)"""
    out = {}
    with open(os.path.join(HERE, "chord_lists.txt"), encoding="ascii") as f:
        for line in f:
            if line.startswith("#") or not line.strip():
                continue
            word, rest = line.split(None, 1)
            if word == "n":
                n = int(rest)
                out[n] = [None, None]
            else:
                out[n][word == "joints"] = [tuple(map(int, p.split())) for p in rest.split(",")]
    return out


def order_of_chords(n, lists):
    """the n/2 chords in the order of the curve, each directed, from the midpoint 2 to the midpoint 0"""
    b = next(x for x in lists if (n-x) % 6 == 0)
    chords, joints = lists[b]
    k = n-b

    def g(x):
        return x+k if x >= 7 else x
    chords = [(g(a), g(c)) for a, c in chords if (a, c) != (5, 8)]+[(j, j+3) for j in range(5, 7+k, 2)]
    joints = [(g(a), g(c)) for a, c in joints if (a, c) not in ((4, 7), (6, 9))]+[(j, j+3) for j in range(4, 8+k, 2)]
    along = {x: y for a, c in chords for x, y in ((a, c), (c, a))}
    outside = {x: y for a, c in joints for x, y in ((a, c), (c, a))}
    if sorted(along) != list(range(n)) or sorted(outside) != [x for x in range(n) if x not in (0, 2)]:
        raise ValueError("chord lists")
    x = 2
    seq = []
    while True:
        y = along[x]
        seq.append((x, y))
        if y == 0:
            break
        x = outside[y]
    if len(seq) != n//2:
        raise ValueError("more than one curve")
    return seq


def meet(p, q, r, s):
    """intersection of the lines pq and rs"""
    u, v = (q[0]-p[0], q[1]-p[1]), (s[0]-r[0], s[1]-r[1])
    t = ((r[0]-p[0])*v[1]-(r[1]-p[1])*v[0])/(u[0]*v[1]-u[1]*v[0])
    return (p[0]+t*u[0], p[1]+t*u[1])


def construct(n, d1, d2, lists):
    """polygon with n/2+1 links; its last link joins two points behind the midpoints 0 and 2, at distances of about d1 and
    d2 edge lengths; all coordinates are rounded to nine decimals"""
    V = regular(n, D)
    mid = [((V[k][0]+V[(k+1) % n][0])/2, (V[k][1]+V[(k+1) % n][1])/2) for k in range(n)]
    seq = order_of_chords(n, lists)
    P = [meet(mid[a], mid[b], mid[c], mid[d]) for (a, b), (c, d) in zip(seq, seq[1:])]
    edge = math.dist([float(x) for x in V[0]], [float(x) for x in V[1]])

    def behind(a, b, t):
        """the point on the line from midpoint a to midpoint b, t edges behind b"""
        s = F(float(t)*edge/math.dist([float(x) for x in mid[a]], [float(x) for x in mid[b]])).limit_denominator(10**6)
        return (mid[b][0]+s*(mid[b][0]-mid[a][0]), mid[b][1]+s*(mid[b][1]-mid[a][1]))
    P += [behind(seq[-1][0], 0, d1), behind(seq[0][1], 2, d2)]
    return [tuple(F(round(x*10**9), 10**9) for x in p) for p in P]


def drawing(n, lists):
    """the first pair of distances for which the verifier accepts"""
    for d1 in STUBS:
        for d2 in STUBS:
            P = construct(n, d1, d2, lists)
            if verify(P, regular(n, D), n//2+1)[0]:
                return P
    raise ValueError("no drawing for n = %d" % n)


def judge(P, n, want, margin):
    """verify, and compare the least distance with margin"""
    S = regular(n, D)
    v = verify(P, S, want)
    d2 = distance2(P, S)
    return v, d2 > margin**2 and margin > F(1, 10**12), math.floor(math.sqrt(d2)*10**5)/10**5


def run_thirteen():
    P = stored()[13]
    with open(os.path.join(HERE, "gj61-links.tex"), encoding="utf8") as f:
        tex = f.read()
    part = tex[tex.index(r"\label{prop:thirteen}"):]
    part = part[:part.index(r"\end{gather*}")]
    printed = [(F(a), F(b)) for a, b in re.findall(r"\((-?[\d.]+),(-?[\d.]+)\)", part)]
    v, far, d = judge(P, 13, 7, F(5, 1000))
    print("Proposition 6.4: %d links, vertices as printed in the paper: %s" % (len(P), P == printed))
    print("drawing of the 13 rational points: %s, %d crossings" % (show(v), v[2]))
    print("least distance of a point from the polygon: more than %.5f; larger than 0.005: %s" % (d, far))
    return v[0] and far and P == printed


def run_even(first, last):
    lists, old = chord_lists(), stored()
    values = range(first+first % 2, last+1, 2)
    good = 0
    for n in values:
        seq = order_of_chords(n, lists)
        other = sum((b-a) % n != 3 and (a-b) % n != 3 for a, b in seq)
        P = drawing(n, lists)
        v, far, d = judge(P, n, n//2+1, F(1, 10**4))
        ok = v[0] and far and P == old.get(n) and other <= 5
        good += ok
        print("n = %d: %d links, %d crossings, %s; distance more than %.5f, larger than 0.0001: %s; chords "
              "between edges that are not three apart: %d; equal to polygons.txt: %s"
              % (n, len(P), v[2], show(v), d, far, other, P == old.get(n)), flush=True)
    print("Proposition 6.9: %d of %d values of n" % (good, len(values)))
    return good == len(values) > 0


def run_write():
    lists = chord_lists()
    thirteen = "-3.6,-14.46 -0.22,2.33 10.64,-17.16 -16.45,22.84 1.32,-0.9 -3.17,-0.6 1.16,1.08"
    lines = ["# Drawings for the vertices (cos(2 pi j/n), sin(2 pi j/n)), j = 0, ..., n-1, of the regular n-gon.",
             "# Every line: n: the vertices of the polygon in their order. 13: Proposition 6.4, 7 links.",
             "# 16, 18, ..., 60: Proposition 6.9, n/2+1 links.", "13: "+thirteen]
    for n in range(16, 62, 2):
        P = drawing(n, lists)
        lines.append("%d: " % n+" ".join("%.9f,%.9f" % tuple(map(float, p)) for p in P))
        if [tuple(F(x) for x in v.split(",")) for v in lines[-1].split(": ")[1].split()] != P:
            raise ValueError("decimals")
    with open(os.path.join(HERE, "polygons.txt"), "w", encoding="ascii", newline="\n") as f:
        f.write("\n".join(lines)+"\n")
    print("polygons.txt written: %d polygons" % (len(lines)-3))
    return True


def run_control():
    P = stored()
    Q = P[13][:1]+[(F(-3, 10), F(1, 2))]+P[13][2:]
    a, _, _ = judge(Q, 13, 7, F(5, 1000))
    print("13-gon, second vertex moved to (-0.3,0.5):", show(a))
    lists = chord_lists()
    b, _, _ = judge(construct(28, F(40), F(3, 8), lists), 28, 15, F(1, 10**4))
    print("n = 28, last link too far away:", show(b))
    c, _, _ = judge(P[30], 28, 15, F(1, 10**4))
    print("n = 28 with the polygon for n = 30:", show(c))
    return a[0] or b[0] or c[0]


if __name__ == '__main__':
    a = sys.argv[1:]
    if a == ['thirteen']:
        finish(run_thirteen())
    if len(a) == 3 and a[0] == 'even' and a[1].isdigit() and a[2].isdigit():
        finish(run_even(int(a[1]), int(a[2])))
    if a == ['write']:
        finish(run_write())
    if a == ['control']:
        finish(run_control())
    sys.exit("usage: python regular_polygons.py thirteen | even FIRST LAST | write | control")
