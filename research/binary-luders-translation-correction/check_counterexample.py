from fractions import Fraction as Q
from pathlib import Path
import json

def mm(a,b): return [[sum(x*y for x,y in zip(r,c)) for c in zip(*b)] for r in a]
def tr(a): return list(map(list,zip(*a)))
def eye(n): return [[Q(i==j) for j in range(n)] for i in range(n)]
def sub(a,b): return [[x-y for x,y in zip(r,s)] for r,s in zip(a,b)]
I=eye(2);X=[[Q(0),Q(1)],[Q(1),Q(0)]]
A=[[(x+y)/2 for x,y in zip(r,s)] for r,s in zip(I,X)]
B=sub(I,A)
U=[A[i]+B[i] for i in range(2)]+[B[i]+A[i] for i in range(2)]
E=I+[[Q(0),Q(0)] for _ in range(2)]
P=eye(4)
for i in [2,3]:P[i][i]=Q(0)
assert mm(tr(U),U)==eye(4)
assert mm(A,A)==A and mm(tr(E),E)==I and mm(P,E)==E
bad=mm(mm(tr(U),sub(eye(4),P)),E)
expected=mm(E,B)
assert bad==[[Q(0),Q(0)] for _ in range(4)] and bad!=expected
for projection,branch in [(P,A),(sub(eye(4),P),B)]:
 assert mm(mm(mm(tr(U),projection),U),E)==mm(E,branch)
# Actual S3 gauge orbit in the reviewed thirteen-edge graph, v=(0,0).
e=(0,1,2);a=(1,0,2)
def mul(g,h):return tuple(g[h[i]] for i in range(3))
def inv(g):return tuple(g.index(i) for i in range(3))
edges=[('h',x,y) for x in range(3) for y in range(3)]+[('v',x,y) for x in range(2) for y in range(2)]
c0={t:e for t in edges}
def gauge(c):
 out={}
 for t in edges:
  kind,x,y=t
  src=(None if x==0 else (0,y) if x==1 else (1,y)) if kind=='h' else (x,y)
  tgt=((0,y) if x==0 else (1,y) if x==1 else None) if kind=='h' else (x,y+1)
  out[t]=mul(mul(a if src==(0,0) else e,c[t]),inv(a) if tgt==(0,0) else e)
 return out
c1=gauge(c0)
assert c1!=c0 and gauge(c1)==c0
out={'status':'Exact rational counterexample to the generated Lean formula only; the English paper already contains U* P U.','actual_S3_orbit_changed_edges':[str(t) for t in edges if c1[t]!=c0[t]],'missing_U_rejected_branch':[[str(x) for x in r] for r in bad],'required_rejected_branch':[[str(x) for x in r] for r in expected],'checks':['U is unitary','A is an orthogonal projector','E is an isometry with P E=E','missing-U b=1 identity is false','both corrected U-adjoint P-b U E identities hold','actual thirteen-edge S3 gauge action has the displayed invariant two-configuration orbit'],'interpretation':'L={e,(01)}, v=(0,0), normalized two-element Hadamard ancilla preparation; U is its prepare-controlled-gauge-unprepare block on that invariant orbit. All remaining physical orbits are unchanged by this restriction argument.'}
Path(__file__).with_name('counterexample.json').write_text(json.dumps(out,indent=2)+'\n')
print('Exact rational counterexample and corrected identities verified.')
