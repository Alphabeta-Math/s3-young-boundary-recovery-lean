from pathlib import Path
import json
root=Path(__file__).resolve().parents[2]
here=Path(__file__).resolve().parent
q=json.loads((root/'translations/QuantumCodeDistance.json').read_text())
l=json.loads((root/'translations/LocalOperatorSupport.json').read_text())
generic=(here/'Generic.lean').read_text()
extra='''import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.PiTensorProduct.Finite
import Mathlib.Order.ConditionallyCompleteLattice.Basic
'''
prefix=q['type'].split("Σ' (P : Module.End Complex HP)")[0]
suffix=q['type'].split('(distance : Nat),\n',1)[1]
helper_type=prefix+'''let P : Module.End Complex HP := projectorFor V
let detectable : Module.End Complex HP → Prop := detectableFor V
let distance : Nat := distanceFor V
'''+suffix
proof='''fun n hn H factorNorm factorInner factorFinite HP physicalNorm physicalInner register =>
  letI : FiniteDimensional Complex HP := Module.Finite.equiv register
  fun registerInner HL logicalNorm logicalInner logicalFinite hK V => by
    classical
    let supportData := LocalOperatorSupport n H
    let weight : Module.End Complex HP → Nat := fun E =>
      supportData.2.2.2.1 (Equiv.refl (Fin n))
        (LinearEquiv.conj (LinearEquiv.symm register) E)
    exact QuantumCodeDistanceHelper.properties n weight hK V
'''
wrapper='theorem QuantumCodeDistance_properties :\n'+helper_type+' :=\n'+proof
(here/'ExactWrapper.lean.in').write_text('''-- Exact unconditioned wrapper source. Requires the actual global compiled
-- LocalOperatorSupport supplier; this file is not standalone compilation evidence.
'''+wrapper)
prelude=extra+generic+'\n'
conditional='''-- DEVELOPMENT ONLY: the actual registered support supplier is explicitly
-- bound below. This checks the connection expression, not supplier closure.
section DevelopmentProbe
variable {LocalOperatorSupport :
'''+l['type']+'}\n\n'
endpoint='\nnoncomputable def QuantumCodeDistance :\n'+q['type']+' :=\n'+q['value']+'\n'
(here/'Development.lean').write_text(prelude+conditional+wrapper+endpoint+'''
#print QuantumCodeDistance_properties
#print axioms QuantumCodeDistance_properties
#print axioms QuantumCodeDistance
end DevelopmentProbe
''')
(here/'CompleteSupportSource.lean.in').write_text(prelude+wrapper+'''
#print axioms QuantumCodeDistance_properties
''')
