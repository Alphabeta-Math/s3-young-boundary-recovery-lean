import json
from pathlib import Path
p = Path(__file__).resolve().parent
state = json.loads((p.parent.parent / 'state.json').read_text())
t = state['translations']['CompleteInstrumentRecordTree']['type']
s = (p / 'Proof.lean.in').read_text()
(p / 'Check.lean').write_text(
    'import Mathlib\nimport Proofs.CompletePhysicalQuantumInstrument\n\n'
    'set_option maxHeartbeats 2000000\nset_option maxRecDepth 8192\n'
    + (p / 'Support.lean.in').read_text()
    + '\ntheorem RootRecordTreeEndpoint : (\n' + t + '\n) :=\n' + s
    + '\n#print axioms RootRecordTreeEndpoint\n\ntheorem RootRecordTreeClosed : (\n'
    + t + '\n) := @RootRecordTreeEndpoint\n#print axioms RootRecordTreeClosed\n')
