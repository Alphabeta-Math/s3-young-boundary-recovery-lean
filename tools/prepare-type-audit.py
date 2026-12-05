#!/usr/bin/env python3
"""Prepare a closed-type import check; never changes native proof credit."""
import hashlib
import json
from pathlib import Path
import re

root = Path(__file__).resolve().parent.parent
state = json.loads((root / 'state.json').read_text())
items = state['plan']['items']
missing = [item['id'] for item in items if item['id'] not in state['proved']]
if missing:
    raise SystemExit(f'Wait for all native proofs: {len(missing)} items remain.')
if state['input'].get('proofWorkspaces'):
    raise SystemExit('Use each assigned workspace for this audit; do not mix toolchains.')

module_root = state['input'].get('moduleRoot', 'Proofs')
checks = {}
snapshots = {}
for item in items:
    name = item['id']
    if not re.fullmatch(r'[A-Za-z_][A-Za-z0-9_]*', name):
        raise SystemExit(f'Unsupported declaration name: {name}')
    statement = state['translations'].get(name) or state.get('proofStatements', {}).get(name)
    if not statement or not isinstance(statement.get('type'), str):
        raise SystemExit(f'Missing native statement: {name}')
    source = root / module_root.replace('.', '/') / (name + '.lean')
    digest = hashlib.sha256(source.read_bytes()).hexdigest()
    receipt = json.loads((root / 'evidence' / (name + '-compile.json')).read_text())
    if (digest != state['proved'][name] or receipt.get('source_sha256') != digest
            or not receipt.get('ok') or receipt['build']['code'] != 0
            or receipt['axioms']['code'] != 0):
        raise SystemExit(f'Source or native compiler receipt changed: {name}')
    snapshots[name] = {'source_sha256': digest,
                       'reviewed_type_sha256': hashlib.sha256(statement['type'].encode()).hexdigest()}
    checks[name] = ('noncomputable def checked_' + name + ' : (\n'
                  + statement['type'] + '\n) := @' + name + '\n'
                  + '#print axioms checked_' + name + '\n')

primary = items[-1]['id']
directory = root / 'evidence/endpoint-type-audits'
directory.mkdir(exist_ok=True)
for item in items:
    name = item['id']
    output = (root / 'evidence/final-endpoint-type-audit.lean' if name == primary
              else directory / (name + '.lean'))
    text = 'import ' + module_root + '.' + name + '\n'
    text += 'set_option maxHeartbeats 2000000\nset_option maxRecDepth 8192\n\nnamespace EndpointTypeAudit\n\n'
    text += checks[name] + '\nend EndpointTypeAudit\n'
    output.write_text(text)
    snapshots[name].update({'audit_file': str(output.relative_to(root)),
                            'audit_sha256': hashlib.sha256(output.read_bytes()).hexdigest()})
output = root / 'evidence/final-endpoint-type-audit.lean'
metadata = {'status': 'Generated only; compiler execution and its result must be recorded separately.',
            'method': 'One isolated fresh import per endpoint, no support parameters, exact reviewed type annotations and explicit @ constants. Separate modules reuse global helper names, so an aggregate import is not asserted.',
            'item_count': len(items), 'snapshots': snapshots,
            'audit_source_sha256': hashlib.sha256(output.read_bytes()).hexdigest()}
(root / 'evidence/final-endpoint-type-audit-inputs.json').write_text(json.dumps(metadata, indent=2) + '\n')
print(f'Prepared {len(items)} isolated closed-type checks; primary file: {output}')
