# Lemma 6.1: every set of at most 5 different triples on at most 6 elements that covers its elements (numbered 0..n-1), every
# ON/OFF state: the closed curves are traced end by end and their number is compared with 1+sum_x|j_x-1|, and "one curve" is
# compared with "every element is in exactly one ON triple".  Then random larger instances.
# usage: python wiring_trace.py [exchanged]     exchanged: two connections are exchanged in every instance (control, must end with FAIL)
import itertools,random,sys
IN,LOOPIN=(0,1,4),(6,9,11)             # per element position of the triple: in-end of the root strand, of the loop strand
OFF={0:2,6:3,1:10,9:5,4:8,11:7}; ON={0:3,6:2,1:5,9:10,4:7,11:8}     # in-end -> out-end
ROOTOUT,LOOPOUT=(2,10,8),(3,5,7)       # the out-ends of the root strand and of the loop strand in the state OFF
control=sys.argv[1:]==['exchanged']
def connections(n,T):
    inc=[[(t,U.index(x)) for t,U in enumerate(T) if x in U] for x in range(n)]; nx={}
    root=[s for x in range(n) for s in inc[x]]
    for (t,p),(u,r) in zip(root,root[1:]+root[:1]): nx[t,ROOTOUT[p]]=(u,IN[r])
    for x in range(n):
        l=inc[x][::-1]
        for (t,p),(u,r) in zip(l,l[1:]+l[:1]): nx[t,LOOPOUT[p]]=(u,LOOPIN[r])
    assert len(nx)==6*len(T)==len(set(nx.values()))
    if control: a,b=list(nx)[:2]; nx[a],nx[b]=nx[b],nx[a]
    return nx
def curves(nx,on):
    seen=set(); c=0
    for s in nx.values():
        if s in seen: continue
        c+=1
        while s not in seen: seen.add(s); s=nx[s[0],(ON if on[s[0]] else OFF)[s[1]]]
    return c
def test(n,T):                         # numbers of states, of states with one curve, of states that contradict the lemma
    nx=connections(n,T); ones=bad=0
    for on in itertools.product((0,1),repeat=len(T)):
        j=[sum(o for o,U in zip(on,T) if x in U) for x in range(n)]; c=curves(nx,on)
        bad+=c!=1+sum(abs(v-1) for v in j) or (c==1)!=(j==[1]*n); ones+=c==1
    return 2**len(T),ones,bad
allI=allS=allB=0
for n in range(3,7):
    tr=list(itertools.combinations(range(n),3)); I=S=O=B=0
    for m in range(1,6):
        for T in itertools.combinations(tr,m):
            if len(set().union(*T))==n: s,o,b=test(n,T); I+=1; S+=s; O+=o; B+=b
    print(f'{n} elements, at most 5 triples: instances {I}, states {S}, states with one curve {O}, failures {B}'); allI+=I; allS+=S; allB+=B
print(f'together: instances {allI}, states {allS}, failures {allB}')
r=random.Random(3); S=O=B=0
for _ in range(400):
    n=3*r.randint(2,5); p=list(range(n)); r.shuffle(p); T=[tuple(p[i:i+3]) for i in range(0,n,3)]+[tuple(r.sample(range(n),3)) for _ in range(r.randint(1,5))]; r.shuffle(T)
    s,o,b=test(n,T); S+=s; O+=o; B+=b
print(f'random: 400 instances with 6 to 15 elements and at most 10 triples, states {S}, states with one curve {O}, failures {B}')
nx=connections(3,[(0,1,2)]); print(f'one triple: closed curves OFF {curves(nx,(0,))}, ON {curves(nx,(1,))}')
ok=allB==B==0; print('PASS' if ok else 'FAIL'); sys.exit(not ok)
