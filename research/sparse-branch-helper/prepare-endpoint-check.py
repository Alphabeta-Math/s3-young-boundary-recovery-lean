import re,json
from pathlib import Path
p=Path(__file__).resolve().parent
root=p.parent.parent
s=json.loads((root/'state.json').read_text());name='ExactFullLatticeBranchIdentity';t=s['translations'][name]['type']
paths=[root/'research/physical-model-bridges/Bridges.lean',p/'Transitions.lean',p/'ActualBranch.lean.in',p/'Composite.lean.in',p/'MatrixBranch.lean.in',p/'EndpointAdapters.lean.in']
chunks=[x.read_text() for x in paths]
item=next(i for i in s['plan']['items'] if i['id']==name)
imports=list(dict.fromkeys(['Mathlib']+[n for c in chunks for n in re.findall(r'^import (\S+)',c,re.M)]+s['input']['itemImports'].get(name,[])+['Proofs.'+n for n in item['deps']]))
opts='\nset_option maxHeartbeats 2000000\nset_option maxRecDepth 8192\nset_option backward.isDefEq.respectTransparency false\nset_option backward.isDefEq.respectTransparency.types false\n'
support='\n\n'.join(re.sub(r'^import [^\n]+\n','',c,flags=re.M) for c in chunks)+opts
proof=(p/'EndpointProof.lean.in').read_text()
source='\n'.join('import '+n for n in imports)+'\n'+support
source+='\n theorem RootFullBranch : (\n'+t+'\n) :=\n'+proof+'\n#print axioms RootFullBranch\n'
source+='\ntheorem RootFullBranchClosed : (\n'+t+'\n) := @RootFullBranch\n#print axioms RootFullBranchClosed\n'
(p/'EndpointCheck.lean').write_text(source)
(p/'native-connection.json').write_text(json.dumps({'id':name,'reason':'Assembly of the registered physical selected-tuple bijection and existing coordinate actions, with checked sparse matrix-column propagation, exact microscopic normalization, and density/record algebra. All hypotheses and conclusions of the reviewed article endpoint are retained. No new standalone prerequisite or code-correctness assumption. Native credit is requested only after a complete closed-type check.','support':support,'proof':proof,'mathlibImports':['Mathlib'],'statement':{'type':t,'value':None}},indent=2)+'\n')
