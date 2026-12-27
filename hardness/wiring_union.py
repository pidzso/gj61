# Lemma 6.1 by union-find over the ends: all covering sets of at most 4 triples on at most 6 elements in all states, then random
# instances, also with several disjoint copies.
# usage: python wiring_union.py [exchanged]     exchanged: two connections are exchanged in every instance (control, must end with FAIL)
import itertools, random, sys
control = sys.argv[1:] == ['exchanged']
OFF = [(0,2),(6,3),(1,10),(9,5),(4,8),(11,7)]
ON  = [(0,3),(6,2),(1,5),(9,10),(4,7),(11,8)]
ROOT = [(0,2),(1,10),(4,8)]     # (in,out) of the root strand in OFF
LOOP = [(6,3),(9,5),(11,7)]

def connections(nx, triples):
    inc = {x: [] for x in range(nx)}
    for t, T in enumerate(triples):
        for p, x in enumerate(T): inc[x].append((t, p))
    chain = [I for x in range(nx) for I in inc[x]]
    con = []
    for k, I in enumerate(chain):
        J = chain[(k+1) % len(chain)]
        con.append(((I[0], ROOT[I[1]][1]), (J[0], ROOT[J[1]][0])))
    for x in range(nx):
        L = inc[x]; s = len(L)
        for k in range(s):
            I = L[k]; J = L[(k-1) % s]            # from I_{p+1} to I_p, from I_1 to I_s
            con.append(((I[0], LOOP[I[1]][1]), (J[0], LOOP[J[1]][0])))
    assert len(con) == 6*len(triples)
    assert len(set(a for a, b in con)) == len(con) == len(set(b for a, b in con))
    return con

def curves(con, state, m):
    par = {}
    def f(a):
        while par[a] != a:
            par[a] = par[par[a]]; a = par[a]
        return a
    for t in range(m):
        for e in range(12): par[(t, e)] = (t, e)
    for a, b in con: par[f(a)] = f(b)
    for t in range(m):
        for a, b in (ON if state[t] else OFF): par[f((t, a))] = f((t, b))
    return len(set(f(a) for a in par))

def test(nx, triples, states):
    con = connections(nx, triples)
    if control: con[0], con[1] = (con[0][0], con[1][1]), (con[1][0], con[0][1])
    for st in states:
        j = [sum(st[t] for t, T in enumerate(triples) if x in T) for x in range(nx)]
        if curves(con, st, len(triples)) != 1+sum(abs(k-1) for k in j): return False
    return True

n = 0; ns = 0; bad = 0
for nx in range(3, 7):
    allT = list(itertools.combinations(range(nx), 3))
    for m in range(1, 5):
        for tr in itertools.combinations(allT, m):
            if len(set(sum(tr, ()))) < nx: continue
            n += 1; ns += 2**m
            if not test(nx, tr, list(itertools.product((0, 1), repeat=m))): bad += 1
print("instances", n, "states", ns, "instances with a failure", bad)
random.seed(6)
r = 0; rb = 0
for _ in range(300):
    nx = random.randint(4, 12); m = random.randint(4, 14)
    tr = [tuple(random.sample(range(nx), 3)) for _ in range(m)]    # positions in random order
    if len(set(sum(tr, ()))) < nx: continue
    t = random.randint(1, 3)                                       # t copies, elements copy after copy
    big = [tuple(x+c*nx for x in T) for c in range(t) for T in tr]
    r += 1
    if not test(nx*t, big, [[random.randint(0, 1) for _ in big] for _ in range(20)]): rb += 1
print("random instances (with 1 to 3 copies)", r, "instances with a failure", rb)
ok = bad == rb == 0; print("PASS" if ok else "FAIL"); sys.exit(not ok)
