# Numbers in the text that need only arithmetic: Section 1.3, Corollary 4.3, the counts in the proofs of Theorems C and D(ii).
#   python numbers_in_text.py           must end with PASS
#   python numbers_in_text.py control   the estimates of Section 8.3 with T = 106; must end with FAIL
import sys
from drawing import F, finish


def ev(c):
    return c+1 if c % 2 else c+2


def largest(n):
    """L(n), Theorem A"""
    return {1: 3, 3: 6}.get(n, ev(n))


def printed(n):
    """the upper bound of Theorem 9 of Damian et al. for n >= 5"""
    return n+{0: 2, 1: 2, 2: 3, 3: 1}[n % 4]


def by_lemmas(limit):
    """what Lemmas 6 and 7 of Damian et al. give: drawings with (2,4), (5,7), (7,8) points and links; two drawings with n1, n2
    points and e1, e2 links give one with n1+n2-1 points and e1+e2-2 links"""
    base = {2: 4, 5: 7, 7: 8}
    best = dict(base)
    changed = True
    while changed:
        changed = False
        for n1, e1 in list(best.items()):
            for n2, e2 in base.items():
                n, e = n1+n2-1, e1+e2-2
                if n <= limit and e < best.get(n, 10**9):
                    best[n] = e
                    changed = True
    return best


def least(n):
    """Corollary 4.3"""
    m = 3
    while True:
        if m % 2 == 0 and n-1 <= m*(m-4)//2+1:
            return m
        if m % 2 and n-1 <= m*(m-3)//2 and n-1 != m*(m-3)//2-1:
            return m
        m += 1


def block_and_group(T):
    """Section 8.3: a block has c' >= T and 6d'+5 <= c' <= 6d'+10; is |B|(1/7-1/(T+5)) > 115/7 for the smallest one?"""
    size = min(c+d for d in range(1, T) for c in range(max(T, 6*d+5), 6*d+11))
    return size, size*(F(1, 7)-F(1, T+5)) > F(115, 7)


def main():
    lem = by_lemmas(40)
    a, b = [lem[n] for n in range(9, 13)], [printed(n) for n in range(9, 13)]
    print("Section 1.3, n = 9, 10, 11, 12: the lemmas give %s, the theorem states %s" % (a, b))
    ok = a == [12, 14, 13, 15] and b == [11, 13, 12, 14]
    true = all(printed(n) >= largest(n) for n in range(5, 1000))
    print("the upper bounds of the theorem are at least L(n) for 5 <= n < 1000: %s" % true)
    m = [least(n) for n in range(1, 13)]
    print("Corollary 4.3, n = 1 to 12: %s; n = 5: %d, n = 6: %d" % (m, m[4], m[5]))
    ok &= true and m[4] == 6 and m[5] == 5 and largest(5) == 6
    ratio = [F(least(n)**2, 2*n) for n in (10**4, 10**6)]
    print("least^2/(2n) for n = 10^4 and 10^6: %.4f, %.4f" % tuple(map(float, ratio)))
    c = all(n+20-2*N < F(4*n, 5)+24 for n in range(17, 3000) for N in [max(0, -((16-n)//10))])
    print("Theorem C, n+20-2N < 4n/5+24 for N >= (n-16)/10, 17 <= n < 3000: %s" % c)
    size, good = block_and_group(107)
    smaller = [T for T in range(20, 107) if block_and_group(T)[1]]
    print("Section 8.3, T = 107: smallest block %d points, estimate for a group and a block holds: %s; smaller T from 20 on "
          "for which it holds: %s" % (size, good, smaller))
    blocks = all(c1+2 <= F(6*(c1+d1), 7)+F(24, 7) for d1 in range(17, 400) for c1 in range(max(107, 6*d1+5), 6*d1+11))

    def group(a1):
        f = (a1+3)//112
        return (a1+2-f if f >= 2 else a1+3) <= a1-F(a1, 112)+5
    groups = all(group(a1) for a1 in range(1, 5000))

    def case1(n, c1):
        d1 = (c1-5)//6
        return 1 <= d1 < n-c1 and (c1+2)+(n-c1-d1+6)+8 < n-F(c1, 6)+18
    first = all(case1(n, c1) for n in range(12, 300) for c1 in range(11, n) if c1 < 6*(n-c1)+5)
    end = F(16, 17*112) == F(1, 119)
    print("block estimate %s, estimate (3) for loose groups %s, Case 1 %s, 16/(17*112) = 1/119 %s" % (blocks, groups, first, end))
    return ok and c and good and size == 124 and not smaller and blocks and groups and first and end


def control():
    size, good = block_and_group(106)
    print("T = 106: smallest block %d points, estimate for a group and a block holds: %s" % (size, good))
    return good


if __name__ == '__main__':
    if sys.argv[1:] not in ([], ['control']):
        sys.exit("usage: python numbers_in_text.py [control]")
    finish(control() if sys.argv[1:] else main())
