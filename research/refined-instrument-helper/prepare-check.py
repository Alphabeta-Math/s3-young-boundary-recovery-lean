#!/usr/bin/env python3
"""Assemble a local candidate at the exact reviewed type; grants no credit."""
import hashlib
import json
from pathlib import Path
import re

directory = Path(__file__).resolve().parent
root = directory.parent.parent
state = json.loads((root / 'state.json').read_text())
name = 'RefinementToTheDesiredInstrument'
item = next(item for item in state['plan']['items'] if item['id'] == name)
names = ['Permutation.lean', 'S3Coordinates.lean', 'MackeyCoordinates.lean']
chunks = [(directory / name).read_text() for name in names]
imports = list(dict.fromkeys(
    [name for chunk in chunks for name in re.findall(r'^import (\S+)', chunk, re.M)]
    + state['input']['itemImports'].get(name, [])
    + ['Proofs.' + dependency for dependency in item['deps']]))
support = '\n\n'.join(re.sub(r'^import [^\n]+\n', '', chunk, flags=re.M)
                       for chunk in chunks)
proof = (directory / 'EndpointProof.lean.in').read_text()
statement = state['translations'][name]['type']
options = '''
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
'''
source = '\n'.join('import ' + name for name in imports) + '\n' + options
source += support + '\n\ntheorem RootRefinementCandidate : (\n'
source += statement + '\n) :=\n' + proof
source += '\n#print axioms RootRefinementCandidate\n'
source += '\nnoncomputable def RootRefinementClosed : (\n' + statement
source += '\n) := @RootRefinementCandidate\n#print axioms RootRefinementClosed\n'
(directory / 'EndpointCheck.lean').write_text(source)
(directory / 'endpoint-inputs.json').write_text(json.dumps({
    'type_sha256': hashlib.sha256(statement.encode()).hexdigest(),
    'check_sha256': hashlib.sha256(source.encode()).hexdigest(),
    'status': 'Generated only; requires actual compilation and axiom checking',
}, indent=2) + '\n')
