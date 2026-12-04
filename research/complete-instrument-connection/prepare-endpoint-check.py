import re,json
from pathlib import Path
p=Path(__file__).resolve().parent;root=p.parent.parent
state=json.loads((root/'state.json').read_text());name='CompletePhysicalQuantumInstrument'
old=(root/'evidence/agent-work/proof-main-fe6de070-fc75-462f-9508-ac16ae8b8152/Final.lean').read_text()
proof=old[old.rindex('\n(set_option maxHeartbeats'):].split('\n#print axioms')[0].strip()
proof=proof.replace('CompleteInstrument13.accepted','RootCompleteInstrumentConnection.accepted')
proof=proof.replace('CompleteInstrument13.R,\n    ActualCosetCoordinates.R','CompleteInstrument13.R, CompleteInstrument13.representatives,\n    ActualCosetCoordinates.R')
(p/'EndpointProof.lean.in').write_text(proof+'\n')
chunks=[(p/n).read_text() for n in ['CanonicalSupport.lean','Branch.lean.in','Accepted.lean.in']]
imports=list(dict.fromkeys(['Mathlib','Proofs.CoarseCosetReadoutPreservesPhase']+[n for c in chunks for n in re.findall(r'^import (\S+)',c,re.M)]))
support='\n\n'.join(re.sub(r'^import [^\n]+\n','',c,flags=re.M) for c in chunks)
support+='\nset_option maxHeartbeats 2000000\nset_option maxRecDepth 8192\nset_option backward.isDefEq.respectTransparency false\nset_option backward.isDefEq.respectTransparency.types false\n'
t=state['translations'][name]['type']
source='\n'.join('import '+n for n in imports)+'\n'+support
source+='\n\ntheorem RootCompleteInstrument : (\n'+t+'\n) :=\n'+proof+'\n#print axioms RootCompleteInstrument\n'
source+='\ntheorem RootCompleteInstrumentClosed : (\n'+t+'\n) := @RootCompleteInstrument\n#print axioms RootCompleteInstrumentClosed\n'
(p/'EndpointCheck.lean').write_text(source)
(p/'native-connection.unsubmitted.json').write_text(json.dumps({'id':name,'reason':'Exact reviewed full physical instrument connection, integrating the existing checked canonical completeness support with an explicit accepted-branch/subtype transport from the registered protected prototype. No new premise, statement, prerequisite ID, or code-correctness assumption. Submit only after the whole closed-type check actually passes.','support':support,'proof':proof,'mathlibImports':['Mathlib','Proofs.CoarseCosetReadoutPreservesPhase'],'statement':{'type':t,'value':None}},indent=2)+'\n')
