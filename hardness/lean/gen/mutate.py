# python <this folder>/gen/mutate.py <empty folder> [names such as Switch_A; none: all], from the project root: writes changed copies of the two files into the folder and
# compiles them one after the other. Every copy must be refused. Prints one line per copy: exit status, number of errors,
# the theorems that no longer hold (their axioms contain more than the three standard ones) and those that still do.
import os,re,subprocess,sys,time
src=os.path.dirname(os.path.dirname(os.path.abspath(__file__))); out=sys.argv[1]
M=[("Wiring","A","loop strands closed up in the order of the triples, not in the reverse order",
    [("((cyc (At T (ofLex i).1)).symm (ofLex i).2), .loop)","(cyc (At T (ofLex i).1) (ofLex i).2), .loop)"),
     ("    | (i, .loop) => (pair (ofLex i).1 (cyc (At T (ofLex i).1) (ofLex i).2), .loop)\n  left_inv",
      "    | (i, .loop) => (pair (ofLex i).1 ((cyc (At T (ofLex i).1)).symm (ofLex i).2), .loop)\n  left_inv")]),
   ("Wiring","B","no exchange in the state ON",[("  | .root => .loop\n  | .loop => .root","  | .root => .root\n  | .loop => .loop")]),
   ("Wiring","C","j in place of j - 1 in the count",[("1 + \u2211 x, |(numOn T on x : \u2124) - 1| := by","1 + \u2211 x, |(numOn T on x : \u2124)| := by")]),
   ("Switch","A","one direction reflected",[("(-2, -1), (3, 4), (2, -3)]","(-2, -1), (3, 4), (2, 3)]")]),
   ("Switch","B","one base point moved",[("![(1, 2), (-3, -3)","![(1, 3), (-3, -3)")])]
ok=lambda y: set(y.split(', '))<={'propext','Classical.choice','Quot.sound'}
bad=0
for f,k,what,ch in M:
    if sys.argv[2:] and f"{f}_{k}" not in sys.argv[2:]: continue
    s=open(os.path.join(src,f+".lean"),encoding="utf-8").read()
    for i,(a,b) in enumerate(ch):
        assert s.count(a)==1,(f,k,i,s.count(a)); s=s.replace(a,b)
    p=os.path.join(out,f"{f}_{k}.lean"); open(p,"w",encoding="utf-8",newline="\n").write(s)
    t=time.time(); r=subprocess.run(["lake","env","lean","-j1",p],capture_output=True,text=True,encoding="utf-8")
    o=r.stdout+r.stderr; ax=re.findall(r"'\w+\.(\S+)' depends on axioms: \[([^\]]*)\]",o)
    e=len(re.findall(r": error",o)); bad+=r.returncode==0
    print(f"{f}_{k} ({what}): exit {r.returncode}, {e} errors, {time.time()-t:.0f} s; broken: {', '.join(x for x,y in ax if not ok(y))}; "
          f"unaffected: {', '.join(x for x,y in ax if ok(y))}",flush=True)
print("copies accepted (must be 0):",bad)
