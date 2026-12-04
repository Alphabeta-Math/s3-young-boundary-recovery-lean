import json,re
from pathlib import Path
p=Path(__file__).resolve().parent
root=p.parent.parent
s=json.loads((root/'state.json').read_text()); name='UndecoratedKrausSumIsNotTheCosetUnitary'
a=(p/'Sum.lean').read_text()
b=(root/'research/physical-model-bridges/Bridges.lean').read_text()
# Only the generic label adapter, not unrelated physical adapters.
b=b[b.index('namespace PhysicalModelBridges'):b.index('def s3LabelEquiv')]+ '\nend\nend PhysicalModelBridges\n'
support=re.sub(r'^import .*\n','',a,flags=re.M)+'\n'+b
support+='\nset_option maxHeartbeats 2000000\nset_option backward.isDefEq.respectTransparency false\nset_option backward.isDefEq.respectTransparency.types false\n'
proof=(p/'EndpointProof.lean.in').read_text();t=s['translations'][name]['type']
imports=['Mathlib','Proofs.RefinementToTheDesiredInstrument']
source='\n'.join('import '+x for x in imports)+'\n'+support
source+='\nset_option maxHeartbeats 2000000\nset_option backward.isDefEq.respectTransparency false\nset_option backward.isDefEq.respectTransparency.types false\n'
source+='\ntheorem RootUndecorated : (\n'+t+'\n) :=\n'+proof+'\n#print axioms RootUndecorated\n'
source+='\nnoncomputable def RootUndecoratedClosed : (\n'+t+'\n) := @RootUndecorated\n#print axioms RootUndecoratedClosed\n'
(p/'EndpointCheck.lean').write_text(source)
(p/'native-connection.json').write_text(json.dumps({'id':name,'reason':'Exact finite-basis assembly from the registered coset equivalence: orthogonal row sums have Gram matrix three times the identity. Fully compiled closed endpoint check is recorded separately before submission. No additional standalone prerequisite or assumed identity.','support':support,'proof':proof,'mathlibImports':['Mathlib'],'statement':{'type':t,'value':None}},indent=2)+'\n')
