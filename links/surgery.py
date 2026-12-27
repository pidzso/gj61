# Module: the changes of drawings in Lemma 7.1 (one more point), Lemma 7.2 (several polygons to one) and Lemma 8.1 (join).
# "Close" is a small number that is made smaller until the verifier accepts the result; if it never does, ValueError.
from drawing import F, orient, verify


def hits(poly, p, u):
    """the crossings of the line p+tu with the polygon, as sorted pairs (t, link); None if the line meets a vertex"""
    r = []
    for i in range(len(poly)):
        a, b = poly[i], poly[(i+1) % len(poly)]
        sa = u[0]*(a[1]-p[1])-u[1]*(a[0]-p[0])
        sb = u[0]*(b[1]-p[1])-u[1]*(b[0]-p[0])
        if sa == 0 or sb == 0:
            return None
        if (sa > 0) == (sb > 0):
            continue
        s = sa/(sa-sb)
        q = (a[0]+s*(b[0]-a[0]), a[1]+s*(b[1]-a[1]))
        r.append((((q[0]-p[0])*u[0]+(q[1]-p[1])*u[1])/(u[0]**2+u[1]**2), i))
    return sorted(r)


def add_point(poly, S, p, rng):
    """Lemma 7.1: from a drawing of S to a drawing of S and p with four more links"""
    while True:
        u = (F(rng.randint(-99, 99), 7), F(rng.randint(-99, 99), 7))
        h = [x for x in hits(poly, p, u) or [] if x[0] > 0]
        if h:
            break
    tz, i = h[0]
    z = (p[0]+tz*u[0], p[1]+tz*u[1])
    a, b = poly[i], poly[(i+1) % len(poly)]
    d = (b[0]-a[0], b[1]-a[1])
    e = F(1, 1000)
    while e > F(1, 10**60):
        z1, z2 = (z[0]-e*d[0], z[1]-e*d[1]), (z[0]+e*d[0], z[1]+e*d[1])
        k = 2*e*e                       # the two new links cross just before p and end just behind it
        a1 = (p[0]-e*u[0]*tz+k*d[0], p[1]-e*u[1]*tz+k*d[1])
        b1 = (p[0]-e*u[0]*tz-k*d[0], p[1]-e*u[1]*tz-k*d[1])
        new = poly[:i+1]+[z1, a1, b1, z2]+poly[i+1:]
        if verify(new, S+[p], len(poly)+4)[0]:
            return new
        e /= 100
    raise ValueError("Lemma 7.1")


def join(P1, S1, P2, S2, rng):
    """Lemma 8.1: P1 and P2 are drawings of S1 and S2 on different sides of a line, P1 on the left"""
    while True:
        q1, q2 = rng.choice(S1), rng.choice(S2)
        u = (q2[0]-q1[0], q2[1]-q1[1])
        q1 = (q1[0], q1[1]+F(rng.randint(-99, 99), 10**7))
        A, B = hits(P1, q1, u), hits(P2, q1, u)
        if A and B:
            break
    (ta, i), (tb, j) = A[-1], B[0]
    a, b = (q1[0]+ta*u[0], q1[1]+ta*u[1]), (q1[0]+tb*u[0], q1[1]+tb*u[1])
    e = F(1, 1000)
    while e > F(1, 10**60):
        def cut(P, k, x):
            """the two ends of the gap at x in link k in the order of the link, and as (end above, end below) the line"""
            p, q = P[k], P[(k+1) % len(P)]
            d = (q[0]-p[0], q[1]-p[1])
            first, last = (x[0]-e*d[0], x[1]-e*d[1]), (x[0]+e*d[0], x[1]+e*d[1])
            return first, last, (last, first) if u[0]*d[1]-u[1]*d[0] > 0 else (first, last)
        a1, a2, (a_up, _) = cut(P1, i, a)
        b1, b2, (b_up, b_down) = cut(P2, j, b)
        rest1, rest2 = P1[i+1:]+P1[:i+1], P2[j+1:]+P2[:j+1]
        to = b_down if a1 == a_up else b_up             # the new links cross
        new = [a2]+rest1+[a1]+([b2]+rest2+[b1] if to == b2 else [b1]+rest2[::-1]+[b2])
        if verify(new, S1+S2, len(P1)+len(P2)+4)[0]:
            return new
        e /= 100
    raise ValueError("Lemma 8.1")


def crossing_with_others(polys):
    """a crossing of the first polygon with another one"""
    n = len(polys[0])
    for i in range(n):
        a, b = polys[0][i], polys[0][(i+1) % n]
        for k in range(1, len(polys)):
            Q = polys[k]
            for j in range(len(Q)):
                c, d = Q[j], Q[(j+1) % len(Q)]
                if orient(a, b, c)*orient(a, b, d) < 0 and orient(c, d, a)*orient(c, d, b) < 0:
                    return i, k, j, a, b, c, d
    raise ValueError("Lemma 7.2: the union is not connected")


def reconnect(polys, S):
    """first part of the proof of Lemma 7.2: one polygon with two more links for every polygon less, and the points of
    S that it draws (one point fewer for every polygon less)"""
    polys, S = [list(p) for p in polys], list(S)
    while len(polys) > 1:
        i, k, j, a, b, c, d = crossing_with_others(polys)
        u, v = (b[0]-a[0], b[1]-a[1]), (d[0]-c[0], d[1]-c[1])
        t = ((c[0]-a[0])*v[1]-(c[1]-a[1])*v[0])/(u[0]*v[1]-u[1]*v[0])
        x = (a[0]+t*u[0], a[1]+t*u[1])
        e = F(1, 1000)
        while True:
            def close(p, q):
                return (x[0]+e*(p[0]+q[0]-2*x[0]), x[1]+e*(p[1]+q[1]-2*x[1]))
            new = polys[0][:i+1]+[close(a, d)]+polys[k][j+1:]+polys[k][:j+1]+[close(c, b)]+polys[0][i+1:]
            rest = [new]+polys[1:k]+polys[k+1:]
            good = None
            for s in range(len(S)):
                T = S[:s]+S[s+1:]
                r = verify(rest, T)
                if r[0]:
                    good = T
                    break
                if r[1] in ("three links in a point", "links touch", "not connected"):
                    break
            if good is not None:
                break
            e /= 100
            if e < F(1, 10**40):
                raise ValueError("Lemma 7.2")
        polys, S = rest, good
    return polys[0], S
