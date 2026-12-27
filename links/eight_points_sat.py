# Lemma 7.5 by a satisfiability solver (package python-sat).
#   python eight_points_sat.py           is there a system of signs for which (a) and (b) both fail?
#   python eight_points_sat.py control   the same without the clauses for (b); must end with FAIL
# Points 0, ..., 7 are sorted by abscissa, no three on a line. The variable (i,j,k), i<j<k, says that point j lies below
# the line through i and k. For four points i<j<k<l the signs of ijk, ijl, ikl, jkl change at most once; this holds for
# every point set. Every way to separate the pairs by lines through two of the points, moved a little at these points, is
# a conjunction of signs, and a clause says that it fails.
import itertools
import sys
from pysat.solvers import Cadical153


class Signs:
    def __init__(self, n):
        self.n = n
        self.var = {t: i+1 for i, t in enumerate(itertools.combinations(range(n), 3))}
        self.clauses = []
        for a, b, c, d in itertools.combinations(range(n), 4):
            q = [self.var[a, b, c], self.var[a, b, d], self.var[a, c, d], self.var[b, c, d]]
            for x, y, z in itertools.combinations(q, 3):
                self.clauses += [[-x, y, -z], [x, -y, z]]

    def above(self, i, j, k):
        """literal: the line through i and j (i<j) passes above the point k"""
        if i < k < j:
            return self.var[i, k, j]
        if k > j:
            return -self.var[i, j, k]
        return -self.var[k, i, j]

    def no_line(self, pairs):
        """no line close to a line through two points separates all the pairs"""
        for i, j in itertools.combinations(range(self.n), 2):
            ways = [[]]
            for a, b in pairs:
                if i in (a, b) or j in (a, b):
                    continue            # the line is moved at i or j to the side that is needed
                x, y = self.above(i, j, a), self.above(i, j, b)
                ways = [o+c for o in ways for c in ([x, -y], [-x, y])]
            for o in ways:
                self.clauses.append([-z for z in o])

    def no_path(self):
        """no path with two links that bends between the points 3 and 4 separates 0,1 and 2,3 and 4,5 and 6,7"""
        seen = set()
        lines = list(itertools.combinations(range(8), 2))

        def lit(line, k, sign):
            z = self.above(line[0], line[1], k)
            return z if sign > 0 else -z
        for l1, l2 in itertools.permutations(lines, 2):
            for up in itertools.product((1, -1), repeat=4):
                side = [up[t//2]*(1 if t % 2 == 0 else -1) for t in range(8)]
                base = [lit(l1 if t < 4 else l2, t, side[t]) for t in range(8) if t not in (l1 if t < 4 else l2)]
                for o in (1, -1):       # l2 is on the side o of l1 at point 3 and on the other side at point 4
                    way = list(base)
                    for p, need in ((3, o), (4, -o)):
                        if p in l1 and p in l2:
                            continue
                        if p in l1:
                            way.append(lit(l2, p, need))
                        elif p in l2:
                            way.append(lit(l1, p, -need))
                        else:
                            way += [lit(l1, p, -need), lit(l2, p, need)]
                    way = tuple(sorted(set(way)))
                    if not any(-x in way for x in way):
                        seen.add(way)
        for way in seen:
            self.clauses.append([-x for x in way])
        return len(seen)

    def solutions(self, limit):
        n = 0
        with Cadical153(bootstrap_with=self.clauses) as solver:
            while n < limit and solver.solve():
                n += 1
                solver.add_clause([-x for x in solver.get_model()[:len(self.var)]])
        return n


def main(with_paths):
    s = Signs(8)
    for i in range(3):
        s.no_line([(i, i+1), (i+2, i+3), (i+4, i+5)])
    print("variables: %d" % len(s.var))
    if with_paths:
        print("ways to separate the four pairs by a path as in (b): %d" % s.no_path())
    n = s.solutions(100000)
    print("systems of signs for which (a)%s: %d" % (" and (b) both fail" if with_paths else " fails", n))
    print("PASS" if n == 0 else "FAIL")
    return 1 if n else 0


if __name__ == '__main__':
    if sys.argv[1:] not in ([], ['control']):
        sys.exit("usage: python eight_points_sat.py [control]")
    sys.exit(main(not sys.argv[1:]))
