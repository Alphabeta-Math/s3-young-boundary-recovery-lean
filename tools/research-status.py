#!/usr/bin/env python3
"""Read-only status with an optional supervisor checkpoint; never grants credit."""
import argparse
import datetime
import hashlib
import json
from pathlib import Path
import subprocess

parser = argparse.ArgumentParser()
parser.add_argument('--record', action='store_true')
args = parser.parse_args()
root = Path(__file__).resolve().parent.parent
state = json.loads((root / 'state.json').read_text())
revision_file = root / 'evidence/english-current.json'
if not revision_file.exists():
    revision_file = root / 'evidence/english-freeze.json'
revision = json.loads(revision_file.read_text())
matched = all(hashlib.sha256((root / name).read_bytes()).hexdigest() == digest
              for name, digest in revision['inputs'].items())
rows = [line.strip().split(None, 2) for line in
        subprocess.check_output(['ps', '-eo', 'pid=,ppid=,args='], text=True).splitlines()
        if line.strip()]
launcher = str(root / 'tools/codex-worker.py')
wrappers = {int(pid) for pid, parent, command in rows
            if command.startswith('python3 ' + launcher + ' ')}
active = sum(int(parent) in wrappers for pid, parent, command in rows)
reservation_file = root / '.lake/codex-worker-reservations.json'
reserved = json.loads(reservation_file.read_text())['count'] if reservation_file.exists() else 0
lease_file = root / '.lake/codex-collaboration-lease.json'
lease = json.loads(lease_file.read_text()) if lease_file.exists() else {}
external = lease.get('count', 0) if lease.get('active') else 0
planned = state.get('plan', {}).get('items', [])
ids = {item['id'] for item in planned}
pending_foundations = sum(name not in ids for name in
    ['FiniteKrausQuantumOperations', 'PhysicalInstrumentQuantumMechanicsConnection'])
result = {
    'time': datetime.datetime.now(datetime.timezone.utc).isoformat(),
    'reviewed_endpoints': len(state['translations']), 'planned_items': len(planned),
    'kernel_checked_items': len(state['proved']),
    'pending_foundation_admissions': pending_foundations,
    'active_codex_calls': active, 'waiting_or_active_launchers': len(wrappers),
    'reserved_assistant_slots': reserved,
    'leased_collaboration_slots': external,
    'current_english_revision_matches': matched,
    'holds': state.get('proofExternalHolds', {}),
    'blockers': state.get('proofBlockers', {}),
    'raw_stall_reports': {name: {'reports': report.get('reports'),
                                  'reason': report.get('reason')}
                          for name, report in (state.get('proofStalls') or {}).items()
                          if name not in state['proved']},
    'statement_decision_pending': bool(state.get('statementAmendment') and
                                      not state['statementAmendment'].get('decision')),
    'graph_verified_flag': state.get('proofGraph', {}).get('verified', False),
    'native_complete': state['complete'],
}
if args.record:
    with (root / 'evidence/supervision.jsonl').open('a') as stream:
        stream.write(json.dumps(result) + '\n')
print(json.dumps(result, indent=2))
if not matched or active + reserved + external > 3:
    raise SystemExit('Current source binding or worker cap failed; inspect before proceeding.')
