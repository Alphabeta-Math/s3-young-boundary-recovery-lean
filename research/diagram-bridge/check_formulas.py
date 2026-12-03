"""Exact finite checks of derived formulas. No claim of a Lean proof or FT gadget."""
from itertools import permutations, product
from collections import Counter
import json
from pathlib import Path

G = tuple(permutations(range(3)))
e = (0, 1, 2)
a = (1, 0, 2)  # (12)
b = (0, 2, 1)  # (23)
c = (2, 1, 0)  # (13)
H = (e, a)
T = (e, c, b)
def mul(x, y):
    return tuple(x[y[i]] for i in range(3))
def inv(x):
    return tuple(x.index(i) for i in range(3))
def prod(xs):
    v = e
    for x in xs:
        v = mul(v, x)
    return v
def rep(x):
    return next(r for r in T if mul(x, inv(r)) in H)
names = {e: 'e', a: '(12)', b: '(23)', c: '(13)',
         mul(a,b): '(123)', mul(b,a): '(132)'}
assert mul(b, a) == mul(a, c)
double = {mul(mul(k,b),h) for k in H for h in H}
assert set(H).isdisjoint(double) and set(H) | double == set(G)
assert {mul(mul(b,h),inv(b)) for h in H} & set(H) == {e}
assert {g for g in G if all(mul(g,h)==mul(h,g) for h in H)} == set(H)
mackey = []
for g in G:
    p0 = g if g in H else None
    p1 = next(((k,h) for k in H for h in H if mul(mul(k,b),h)==g),None)
    if p1:
        k,h = p1
        assert rep(g) == (b if h==e else c)
        assert mul(g, inv(rep(g))) == (k if h==e else mul(k,a))
    mackey.append({'g': names[g], 'p0': names[p0] if p0 else 0,
                   'p1': [names[k] for k in p1] if p1 else 0})

# Each corrected branch is a deterministic partial permutation on row bases.
# All summations/counts below are exact integers. Common amplitude is
# 6^(-(n-1)/2), versus normalized H-row amplitude 2^(-(n-1)/2).
rows = []
for n in (1,2,3,4):
    by = Counter()
    for gs in product(G, repeat=n):
        rs=[]; hs=[]; prev=e
        for g in gs[:-1]:
            current=mul(prev,g); r=rep(current)
            hs.append(mul(current,inv(r)));rs.append(r);prev=r
        s=rep(mul(prev,gs[-1]))
        hs.append(mul(mul(prev,gs[-1]),inv(s)))
        assert all(h in H for h in hs)
        assert prod(hs) == mul(prod(gs),inv(s))
        assert rep(prod(gs)) == s
        by[(prod(gs),tuple(rs),s,tuple(hs))] += 1
    for x in G:
        s=rep(x)
        for rs in product(T, repeat=n-1):
            outputs={hs: count for (xx,rr,ss,hs),count in by.items()
                     if xx==x and rr==rs and ss==s}
            expected={hs for hs in product(H,repeat=n)
                      if prod(hs)==mul(x,inv(s))}
            assert set(outputs)==expected and set(outputs.values())=={1}
            assert len(outputs)==2**(n-1)
    rows.append({'n':n,'internal_records':3**(n-1),
                 'amplitude_squared':f'1/{3**(n-1)}',
                 'equal_output_fiber_size':2**(n-1)})

# Dismissed concern: this two-edge experiment does NOT reveal the retained bit.
parallel={}
for x in H:
    count=Counter((rep(g),rep(mul(inv(g),x))) for g in G)
    parallel[names[x]]={','.join(names[r] for r in rs):v
                        for rs,v in count.items()}
assert parallel['e'] == parallel['(12)']
for r in T:
    counts = [Counter((rep(g),rep(mul(inv(g),x))) for g in G)
              for x in (r,mul(a,r))]
    assert counts[0] == counts[1]
# The normal-subgroup prefix correction itself fails, even though this
# particular distribution test does not establish irreversible leakage.
g1,g2=b,a
r1,r2=rep(g1),rep(g2)
t2=mul(r1,r2)
bad_second=mul(mul(r1,g2),inv(t2))
assert bad_second==c and bad_second not in H
out={'convention':'mul(x,y)=x∘y; cycles use labels 1,2,3',
     'mackey_table':mackey,'row_checks':rows,
     'naive_parallel_counts_out_of_six':parallel,
     'dismissed_leakage_concern':'two-edge coset readout has equal distributions within each logical coset; no leakage claim',
     'normal_prefix_correction_counterexample':{'g1':'(23)','g2':'(12)',
          'r1':'(23)','r2':'e','corrected_second':'(13) outside H'},
     'status':'exact executable finite checks, not Lean verification'}
Path(__file__).with_name('formula-checks.json').write_text(json.dumps(out,indent=2)+'\n')
print(json.dumps(out,indent=2))
