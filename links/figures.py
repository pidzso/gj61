# The drawings shown in Figures 1 to 4 and the example of Figure 6: coordinates are read from gj61-links.tex and verified.
#   python figures.py           must end with PASS
#   python figures.py control   every polygon with one vertex moved; must end with FAIL
import itertools
import os
import re
import sys
from drawing import F, orient, regular, verify, show, finish

with open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "gj61-links.tex"), encoding="utf8") as f:
    SOURCE = f.read()


def points(s):
    return [(F(a), F(b)) for a, b in re.findall(r"\((-?[\d.]+),(-?[\d.]+)\)", s)]


def figure(label):
    """source text of a figure and the closed polygons drawn in it with thick lines"""
    i = SOURCE.index(r"\label{%s}" % label)
    a = SOURCE.rfind(r"\begin{figure}", 0, i)
    text = SOURCE[a:i]
    return text, [points(z) for z in text.splitlines() if "draw[thick]" in z and "cycle" in z]


def spoil(V):
    """the last vertex moved by one quarter of the last link"""
    a, b = V[-2], V[-1]
    return V[:-1]+[((3*b[0]+a[0])/4-(b[1]-a[1])/2, (3*b[1]+a[1])/4+(b[0]-a[0])/2)]


def main(spoiled):
    results = []

    def judge(what, V, S, links):
        v = verify(spoil(V) if spoiled else V, S, links)
        results.append(v[0])
        print("%s: %d points, %d links: %s" % (what, len(S), len(V), show(v)))
    five = [(F(2*k+1, 2), F(0)) for k in range(5)]
    caption = [(F(8, 9), F(10, 9)), (F(24, 7), F(-10, 7)), (F(10), F(15)), (F(-11), F(-20)), (F(13), F(10)), (F(-12), F(-15))]
    judge("Figure 1, vertices of the caption", caption, five, 6)
    for V in figure("fig:five")[1]:
        judge("Figure 1, polygon as drawn", V, five, 6)
    seven = [(F(2*k+1, 2), F(0)) for k in range(7)]
    judge("Figure 2", figure("fig:needle")[1][0], seven+[(F(7), F(6))], 8)
    judge("Figure 3, right", figure("fig:snake")[1][0], regular(21, shift=F(-1, 4)), 11)
    text, V = figure("fig:tent")
    judge("Figure 4", V[0], points(next(z for z in text.splitlines() if r"\foreach \p" in z)), 16)
    if spoiled:
        return any(results)
    q = [(0, 3), (2, 4), (4, 12), (6, 12), (8, 11), (10, 9), (12, 1), (14, 3)]
    flat = sum(orient(*t) == 0 for t in itertools.combinations(q, 3))

    def met(s):
        """does a line through two of the points meet the three closed segments?"""
        return any(all(orient(a, b, s[k])*orient(a, b, s[k+1]) <= 0 for k in (0, 2, 4)) for a, b in itertools.combinations(s, 2))
    a = [met(q[i:i+6]) for i in range(3)]
    body = figure("fig:eight")[0]
    path = points(next(z for z in body.splitlines() if "draw[thick]" in z))
    s = [orient(*(path[:2] if p[0] < path[1][0] else path[1:]), p) for p in q]
    b = all(s[i]*s[i+1] == -1 for i in (0, 2, 4, 6)) and q[3][0] < path[1][0] < q[4][0]
    print("Figure 6: collinear triples %d; a line as in (a) for i = 1, 2, 3: %s; the path separates the four pairs: %s"
          % (flat, a, b))
    return all(results) and flat == 0 and not any(a) and b


if __name__ == '__main__':
    if sys.argv[1:] not in ([], ['control']):
        sys.exit("usage: python figures.py [control]")
    finish(main(bool(sys.argv[1:])))
