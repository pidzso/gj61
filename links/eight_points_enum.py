# Lemma 7.5 by enumeration of all systems of signs (standard library only).
#   python eight_points_enum.py all          the ten parts one after the other, and their sums
#   python eight_points_enum.py part K       part K of ten, K = 1, ..., 10
#   python eight_points_enum.py control      only q1 and q3 allowed as first points in (a), 1/200 of the systems; must end with FAIL
# Points 1, ..., 8 are sorted by abscissa, no three on a line. The sign (i,j,k), i<j<k, is +1 if point j lies below the
# line ik. For four points i<j<k<l the signs of ijk, ijl, ikl, jkl change at most once; this holds for every point set.
# The systems on 8 points are the extensions of those on 7 points; part K takes every tenth system on 7 points.
import itertools
import sys
from collections import Counter

PARTS = 10


def extend(pat, n):
    """all systems on the points 1..n that extend the system pat on 1..n-1"""
    pairs = list(itertools.combinations(range(1, n), 2))
    d = dict(pat)

    def ok(i, j):               # the four-tuples (.., .., .., n) that contain i and j and are complete
        triples = [(i, k, j) for k in range(i+1, j)]+[(k, i, j) for k in range(1, i)]+[(i, j, k) for k in range(j+1, n)]
        for a, b, c in triples:
            if (a, b, n) in d and (a, c, n) in d and (b, c, n) in d:
                s = (d[a, b, c], d[a, b, n], d[a, c, n], d[b, c, n])
                if sum(s[z] != s[z+1] for z in range(3)) > 1:
                    return False
        return True

    def rec(m):
        if m == len(pairs):
            yield dict(d)
            return
        i, j = pairs[m]
        for s in (1, -1):
            d[i, j, n] = s
            if ok(i, j):
                yield from rec(m+1)
            del d[i, j, n]
    yield from rec(0)


def above(d, z, u, v):
    """+1 if z lies above the line uv (u<v), -1 if below"""
    if z < u:
        return d[z, u, v]
    if z < v:
        return -d[u, z, v]
    return d[u, v, z]


THREE = [[(i, i+1), (i+2, i+3), (i+4, i+5)] for i in (1, 2, 3)]
TRIPLES = [list(itertools.combinations(range(i, i+6), 3)) for i in (1, 2, 3)]
known = {}                      # answers of splits; they depend only on the 20 signs of the six points


def splits(d, i):
    """does a line through two of the points q_i, ..., q_{i+5}, moved a little at these points, separate the three pairs?"""
    key = i, tuple(d[t] for t in TRIPLES[i-1])
    if key not in known:
        pairs = THREE[i-1]
        known[key] = any(all(a in (u, v) or b in (u, v) or above(d, a, u, v) != above(d, b, u, v) for a, b in pairs)
                         for u, v in itertools.combinations(range(i, i+6), 2))
    return known[key]


def seven():
    """the systems on 7 points; prints the numbers of systems"""
    level = [{(1, 2, 3): 1}, {(1, 2, 3): -1}]
    counts = [2]
    for n in range(4, 8):
        level = [e for d in level for e in extend(d, n)]
        counts.append(len(level))
    print("systems on 3, 4, 5, 6, 7 points: %s" % ", ".join(map(str, counts)), flush=True)
    return level


def examine(level, starts=(1, 2, 3)):
    """counts over all extensions to 8 points: all, (a) fails, (a) and (b) fail. For (b) the path of the proof is
    tested: l close to q1q4 and l' close to q5q7 meet between q4 and q5 if and only if q4 lies on the same side of
    q5q7 as q5 of q1q4."""
    c = Counter()
    for d7 in level:
        for d in extend(d7, 8):
            c['all'] += 1
            if any(splits(d, i) for i in starts):
                continue
            c['a'] += 1
            c['ab'] += above(d, 4, 5, 7) != above(d, 5, 1, 4)
    return c


def report(c, what):
    print("%s: %d systems on 8 points; (a) fails for %d; (a) and (b) both fail for %d" % (what, c['all'], c['a'], c['ab']),
          flush=True)


def main(args):
    if args == ['all']:
        level = seven()
        total = Counter()
        for k in range(PARTS):
            c = examine(level[k::PARTS])
            report(c, "part %d of %d" % (k+1, PARTS))
            total.update(c)
        report(total, "total")
        return total['ab'] == 0
    if args == ['control']:
        c = examine(seven()[::200], (1, 3))
        report(c, "control, i = 2 left out in (a), 1/200 of the systems")
        return c['ab'] == 0
    if len(args) == 2 and args[0] == 'part' and args[1] in [str(k+1) for k in range(PARTS)]:
        k = int(args[1])
        c = examine(seven()[k-1::PARTS])
        report(c, "part %d of %d" % (k, PARTS))
        return c['ab'] == 0
    sys.exit("usage: python eight_points_enum.py all | part K | control")


if __name__ == '__main__':
    good = main(sys.argv[1:])
    print("PASS" if good else "FAIL")
    sys.exit(0 if good else 1)
