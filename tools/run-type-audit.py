#!/usr/bin/env python3
"""Run the isolated exact-type checks; this grants no native proof credit."""
import datetime
import hashlib
import json
from pathlib import Path
import re
import subprocess

root = Path(__file__).resolve().parent.parent
inputs_path = root / 'evidence/final-endpoint-type-audit-inputs.json'
metadata = json.loads(inputs_path.read_text())
sha = lambda path: hashlib.sha256(path.read_bytes()).hexdigest()
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
log_path = root / 'evidence/final-endpoint-type-audit.log'
results = {}
started = datetime.datetime.now(datetime.timezone.utc).isoformat()
prefix = ['systemd-run', '--user', '--scope', '--quiet',
          '--slice=leanworkflow-fbf3fbaca44fd3f4.slice', 'bash',
          '/home/lazyinspirit/Projects/workflow-engines/tools/lean-workflow/compile-with-slot.sh',
          '/run/user/1000/leanworkflow-fbf3fbaca44fd3f4.compile.lock',
          'timeout', '--kill-after=8s', '180s',
          '/home/lazyinspirit/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/lake',
          'env', 'lean', '-j1']

with log_path.open('w') as log:
    for index, (name, snapshot) in enumerate(metadata['snapshots'].items(), 1):
        path = root / snapshot['audit_file']
        if sha(path) != snapshot['audit_sha256']:
            raise SystemExit(f'Audit input changed: {name}')
        command = prefix + [snapshot['audit_file']]
        completed = subprocess.run(command, cwd=root, text=True,
                                   stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        output = completed.stdout
        log.write(json.dumps({'item': name, 'command': command,
                              'exit_code': completed.returncode}) + '\n' + output + '\n')
        log.flush()
        constant = 'EndpointTypeAudit.checked_' + name
        pattern = (r"'" + re.escape(constant)
                   + r"'\s+(?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)")
        match = re.search(pattern, output, re.S)
        axioms = ([part.strip() for part in (match.group(1) or '').split(',') if part.strip()]
                  if match else None)
        passed = completed.returncode == 0 and axioms is not None and set(axioms) <= allowed
        results[name] = {'exit_code': completed.returncode, 'axioms': axioms,
                         'passed': passed, 'audit_source_sha256': snapshot['audit_sha256']}
        if not passed:
            break
        if index % 10 == 0 or index == len(metadata['snapshots']):
            print(f'Checked {index}/{len(metadata["snapshots"])} exact endpoint types.', flush=True)

# A successful run must still bind the current reviewed statements and sources.
state = json.loads((root / 'state.json').read_text())
current = True
for name, snapshot in metadata['snapshots'].items():
    statement = state['translations'].get(name) or state.get('proofStatements', {}).get(name)
    source = root / state['input'].get('moduleRoot', 'Proofs').replace('.', '/') / (name + '.lean')
    current &= bool(statement and sha(source) == snapshot['source_sha256']
                    == state['proved'].get(name)
                    and hashlib.sha256(statement['type'].encode()).hexdigest()
                    == snapshot['reviewed_type_sha256'])
passed = (current and len(results) == metadata['item_count']
          and all(result['passed'] for result in results.values()))
files = [inputs_path, log_path, root / 'tools/prepare-type-audit.py',
         root / 'tools/run-type-audit.py']
files += [root / value['audit_file'] for value in metadata['snapshots'].values()]
receipt = {'started_at': started,
           'finished_at': datetime.datetime.now(datetime.timezone.utc).isoformat(),
           'exit_code': 0 if passed else 1, 'standard_axioms_only': passed,
           'item_count': len(results), 'current_native_bindings_match': current,
           'method': metadata['method'], 'results': results,
           'inputs': {str(path.relative_to(root)): sha(path) for path in files}}
(root / 'evidence/final-endpoint-type-audit-result.json').write_text(json.dumps(receipt, indent=2) + '\n')
if not passed:
    raise SystemExit('Exact-type audit did not pass; inspect the bound log and result.')
print('All isolated exact-type checks and standard-axiom audits passed.', flush=True)
