#!/usr/bin/env python3
"""Exact integer S3/distance-three checks. Standard library only; no Lean claims."""
from itertools import permutations, product, combinations
from collections import Counter, defaultdict
import json
from pathlib import Path
G=list(permutations(range(3))); e=(0,1,2); a=(1,0,2); b=(2,1,0); c=(0,2,1)
def mul(x,y):return tuple(x[y[i]] for i in range(3))
def inv(x):return tuple(x.index(i) for i in range(3))
H=[e,a]; R=[e,b,c]
def rep(x):return next(r for r in R if mul(x,inv(r)) in H)
verts=[(x,y) for y in range(3) for x in (1,2)]
edges=[((x,y),(x+1,y)) for y in range(3) for x in range(3)] + [((x,y),(x,y+1)) for y in range(2) for x in (1,2)]
idx={z:i for i,z in enumerate(edges)}
top=[idx[((x,2),(x+1,2))] for x in range(3)]
right=[idx[((2,y),(3,y))] for y in range(3)]
def config(g,q):
 u={**dict(zip(verts,q)),**{(0,y):g for y in range(3)},**{(3,y):e for y in range(3)}}
 return tuple(mul(u[s],inv(u[t])) for s,t in edges)
def gauge(z,v,s):
 out=list(z)
 for i,(u,w) in enumerate(edges):
  if u==v:out[i]=mul(s,out[i])
  if w==v:out[i]=mul(out[i],inv(s))
 return tuple(out)
def protocol(z):
 s1=rep(z[top[0]]);z=gauge(z,(1,2),s1)
 s2=rep(z[top[1]]);z=gauge(z,(2,2),s2)
 r=rep(z[top[2]]);z=list(z)
 for j in right:z[j]=mul(z[j],inv(r))
 return (s1,s2,r),tuple(z)
def recover_potentials(z):
 q=[]
 for y in range(3):
  q2=z[idx[((2,y),(3,y))]]
  q1=mul(z[idx[((1,y),(2,y))]],q2)
  q.extend([q1,q2])
 return tuple(q)
# Original graph with rough boundaries collapsed to L,R.
def node(v):return 'L' if v[0]==0 else 'R' if v[0]==3 else v
ge=[(node(s),node(t)) for s,t in edges];ns=['L','R']+verts
checked=0
for k in range(3):
 for S in combinations(range(13),k):
  remaining=[z for i,z in enumerate(ge) if i not in S]
  reached={'L'}
  while True:
   nxt=reached|{v for u,v in remaining if u in reached}|{u for u,v in remaining if v in reached}
   if nxt==reached:break
   reached=nxt
  assert len(reached)==8,('complement disconnected',S)
  # S is a forest, and contains no L-to-R path.
  parent={v:v for v in ns}
  def root(v):
   while parent[v]!=v:v=parent[v]
   return v
  for i in S:
   u,v=ge[i];ru,rv=root(u),root(v);assert ru!=rv;parent[ru]=rv
  assert root('L')!=root('R')
  checked+=1
# Mixed output code diagonal marginals, all 91 supports of size <=2.
domains=[G,G,G,G,H,H]
outputs={h:[config(h,q) for q in product(*domains)] for h in H}
marginals=0
for k in range(3):
 for S in combinations(range(13),k):
  cs=[Counter(tuple(z[i] for i in S) for z in outputs[h]) for h in H]
  assert cs[0]==cs[1],('logical-dependent marginal',S)
  assert len(set(cs[0].values()))==1, ('nonuniform allowed support',S)
  marginals+=1
# Exhaust full physical ideal circuit, tracking every microscopic configuration.
branches=0
parallel_accepted=0
for g in G:
 seen=defaultdict(set)
 for q in product(G,repeat=6):
  rec,z=protocol(config(g,q));h=mul(g,inv(rec[2]));qp=recover_potentials(z)
  assert h in H and qp[4] in H and qp[5] in H
  assert z==config(h,qp),('orientation error',g,q,rec)
  assert qp not in seen[rec];seen[rec].add(qp)
  if rec[0]==rec[1]==e:
   original=config(g,q)
   assert original[top[0]] in H and original[top[1]] in H
   direct=list(original)
   for j in right:direct[j]=mul(direct[j],inv(rec[2]))
   assert tuple(direct)==z
   parallel_accepted+=1
 assert len(seen)==9 and {len(s) for s in seen.values()}=={5184}
 branches+=len(seen)
# No fixed gauge-prefix correction after simultaneous nonnormal H-coset reads.
solutions=[]
for t1,t2 in product(G,repeat=2):
 if all(mul(x,inv(t1)) in H for x in [b,mul(a,b)]) and all(mul(mul(t1,y),inv(t2)) in H for y in H):solutions.append((t1,t2))
assert not solutions
# Mackey dimensions and source-centralizer checks.
doublecosets={frozenset(mul(mul(x,r),y) for x in H for y in H) for r in G}
assert sorted(map(len,doublecosets))==[2,4]
centralizer=[g for g in G if all(mul(g,h)==mul(h,g) for h in H)]
normalizer=[g for g in G if {mul(mul(g,h),inv(g)) for h in H}==set(H)]
assert set(centralizer)==set(normalizer)==set(H)
# Exact R={e,(13),(23)} vs A3-transversal conversion h_r, k_r, with r=h_r k_r.
A3=[e,(1,2,0),(2,0,1)]
conversion={str(r):next((h,k) for h in H for k in A3 if mul(h,k)==r) for r in R}
summary={'group_order':6,'edges':13,'gauge_vertices':6,'input_orbit_size':6**6,'output_orbit_size':2**2*6**4,'graph_supports_verified':checked,'mixed_marginals_verified':marginals,'physical_branch_cases_verified':branches,'input_configurations_verified':6**7,'branch_amplitude':'1/3','parallel_accepted_configurations':parallel_accepted,'parallel_success_probability':'1/9','fixed_two-prefix_solutions':solutions,'mackey_H_H_dimensions':sorted(map(len,doublecosets)),'transversal_conversion':conversion,'scope':'Exact finite algebra/code calculations; no check-circuit fault-tolerance or Lean certification.'}
Path(__file__).with_name('exploration-results.json').write_text(json.dumps(summary,indent=2)+'\n')
print(json.dumps(summary,indent=2))
