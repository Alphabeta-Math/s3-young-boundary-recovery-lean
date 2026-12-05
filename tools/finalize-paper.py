#!/usr/bin/env python3
"""Guarded editorial-only final paper update; does not grant Lean credit."""
import argparse
import datetime
import hashlib
import json
from pathlib import Path
import subprocess

root = Path(__file__).resolve().parent.parent
parser = argparse.ArgumentParser()
parser.add_argument('action', choices=['prepare', 'bind'])
args = parser.parse_args()
state = json.loads((root / 'state.json').read_text())
items = state['plan']['items']
if any(item['id'] not in state['proved'] for item in items):
    raise SystemExit('Wait for every native proof.')
if not state.get('proofGraph', {}).get('verified'):
    raise SystemExit('Wait for the continuing coordinator actual-link verification.')
if (root / '.lean-workflow.lock').exists():
    raise SystemExit('Wait for the native controller to exit and release its lock.')
audit_path = root / 'evidence/final-endpoint-type-audit-result.json'
if not audit_path.exists():
    raise SystemExit('The actual final closed-type audit receipt is required.')
audit = json.loads(audit_path.read_text())
if (audit.get('exit_code') != 0 or not audit.get('standard_axioms_only')
        or audit.get('item_count') != len(items)):
    raise SystemExit('The actual closed-type audit has not passed for all items.')

sha = lambda data: hashlib.sha256(data).hexdigest()
audit_inputs_path = root / 'evidence/final-endpoint-type-audit-inputs.json'
audit_inputs = json.loads(audit_inputs_path.read_text())
audit_source_path = root / 'evidence/final-endpoint-type-audit.lean'
if (sha(audit_source_path.read_bytes()) != audit_inputs['audit_source_sha256']
        or audit_inputs.get('item_count') != len(items)):
    raise SystemExit('The closed-type audit source or inventory changed.')
for name, digest in audit.get('inputs', {}).items():
    if sha((root / name).read_bytes()) != digest:
        raise SystemExit(f'Closed-type audit evidence changed: {name}')
for required in ('evidence/final-endpoint-type-audit.lean',
                 'evidence/final-endpoint-type-audit-inputs.json',
                 'evidence/final-endpoint-type-audit.log'):
    if required not in audit.get('inputs', {}):
        raise SystemExit(f'Missing hash-bound closed-type audit evidence: {required}')
for item in items:
    name = item['id']
    source = root / state['input'].get('moduleRoot', 'Proofs').replace('.', '/') / (name + '.lean')
    receipt = json.loads((root / 'evidence' / (name + '-compile.json')).read_text())
    digest = sha(source.read_bytes())
    if (digest != state['proved'][name] or receipt.get('source_sha256') != digest
            or not receipt.get('ok') or receipt['build']['code'] != 0
            or receipt['axioms']['code'] != 0):
        raise SystemExit(f'Native source/receipt changed after verification: {name}')
    snapshot = audit_inputs['snapshots'].get(name, {})
    statement = state['translations'].get(name) or state.get('proofStatements', {}).get(name)
    if (snapshot.get('source_sha256') != digest or not statement
            or snapshot.get('reviewed_type_sha256') != sha(statement['type'].encode())):
        raise SystemExit(f'Closed-type audit no longer binds the current endpoint: {name}')
    audit_file = snapshot.get('audit_file')
    result = audit.get('results', {}).get(name, {})
    if (not audit_file or sha((root / audit_file).read_bytes()) != snapshot.get('audit_sha256')
            or audit.get('inputs', {}).get(audit_file) != snapshot.get('audit_sha256')
            or result.get('exit_code') != 0 or not result.get('passed')
            or result.get('audit_source_sha256') != snapshot.get('audit_sha256')
            or result.get('axioms') is None
            or not set(result['axioms']) <= {'propext', 'Classical.choice', 'Quot.sound'}):
        raise SystemExit(f'Missing current successful isolated endpoint audit: {name}')
now = datetime.datetime.now(datetime.timezone.utc).isoformat()
record_path = root / 'evidence/final-editorial-update.json'

if args.action == 'prepare':
    if record_path.exists():
        raise SystemExit('Final editorial record already exists; inspect before editing again.')
    current = root / 'evidence/english-current.json'
    baseline = json.loads(current.read_text())
    for name, digest in baseline['inputs'].items():
        if sha((root / name).read_bytes()) != digest:
            raise SystemExit(f'Frozen current English revision changed: {name}')
    (root / 'evidence/english-current-before-final.json').write_bytes(current.read_bytes())
    changes = {}
    new_texts = {}

    def edit(name, replacements):
        path = root / name
        old = path.read_text()
        new = old
        for before, after in replacements:
            if new.count(before) != 1:
                raise SystemExit(f'Expected unique editorial anchor in {name}: {before[:60]}')
            new = new.replace(before, after, 1)
        new_texts[name] = new
        changes[name] = {'before_sha256': sha(old.encode()), 'after_sha256': sha(new.encode()),
                         'exact_replacements': replacements}

    bib = r'''\bibitem{KnillLaflamme} Emanuel Knill and Raymond Laflamme,
\emph{Theory of quantum error-correcting codes},
Physical Review A \textbf{55}, 900 (1997),
\url{https://doi.org/10.1103/PhysRevA.55.900}.
\bibitem{PreskillFoundations} John Preskill,
\emph{Lecture Notes for Ph219/CS219: Quantum Information},
Chapter 2, Sections 2.1 and 2.3.1 (July 2015),
\url{https://www.preskill.caltech.edu/ph219/chap2_15.pdf};
Chapter 3, Sections 3.1.2, 3.2.4 and 3.2.6 (October 2018),
\url{https://www.preskill.caltech.edu/ph219/chap3_15.pdf}.
'''
    edit('english/s3-young-boundary-recovery.tex', [
        ('\n\\section{Objective and relation to the open problem}',
         '\n\\par\\smallskip\\noindent$\\checkmark$ \\textbf{Lean verified.}\n\n\\section{Objective and relation to the open problem}'),
        ('No confirmed error in consulted literature was established.',
         'No confirmed error was found in the research articles used for the construction.'),
        ('\\end{thebibliography}', bib + '\\end{thebibliography}')])
    edit('english/physical-construction.tex', [
        ('Knill--Laflamme conditions for this error family',
         'Knill--Laflamme conditions~\\cite{KnillLaflamme} for this error family')])
    edit('english/quantum-foundations.tex', [
        ('We adopt the standard finite-dimensional model of quantum mechanics.',
         'We adopt the standard finite-dimensional model of quantum mechanics~\\cite{PreskillFoundations}.')])
    intro_path = root / 'README-introduction.md'
    old_intro = intro_path.read_text()
    edit('README-introduction.md', [
        ('\n## Paper and quantum foundations', '\n✓ **Lean verified.**\n\n## Paper and quantum foundations'),
        ("The article's remaining proofs are undergoing formal verification.",
         "Every reviewed result has passed independent Lean compilation and the standard-axiom audit. The repository retains the checked dependencies and source receipts. See the [verification and source audit](source/final-verification-and-integrity.md) for the exact scope and import-composition limitation.")])
    readme = root / 'README.md'
    old = readme.read_text()
    if old.count(old_intro.strip()) != 1:
        raise SystemExit('Generated README introduction differs; update it explicitly.')
    new = old.replace(old_intro.strip(), new_texts['README-introduction.md'].strip(), 1)
    new_texts['README.md'] = new
    changes['README.md'] = {'before_sha256': sha(old.encode()), 'after_sha256': sha(new.encode()),
                            'operation': 'Replace exactly the existing introduction with the updated introduction.'}
    for name, content in new_texts.items():
        path = root / name
        temporary = path.with_name(path.name + '.editorial-tmp')
        temporary.write_text(content)
        temporary.replace(path)
    record_path.write_text(json.dumps({'prepared_at': now,
        'status': 'Editorial source updated; PDF rebuild and visual inspection still required.',
        'scope': 'Plain verified tick, two verified source citations and bibliography entries, precise source-status wording, and current README status. Mathematical statements, assumptions and proof arguments unchanged.',
        'changes': changes, 'baseline': 'evidence/english-current-before-final.json'}, indent=2) + '\n')
    print('Prepared the guarded editorial changes. Rebuild twice and inspect the PDF before binding.')
else:
    record = json.loads(record_path.read_text())
    for name, change in record['changes'].items():
        if sha((root / name).read_bytes()) != change['after_sha256']:
            raise SystemExit(f'Editorial source changed unexpectedly: {name}')
    baseline = json.loads((root / record['baseline']).read_text())
    for name, digest in baseline['inputs'].items():
        if name.endswith('.tex') and name not in record['changes']:
            if sha((root / name).read_bytes()) != digest:
                raise SystemExit(f'Unplanned mathematical source edit: {name}')
    pdf = root / 'english/s3-young-boundary-recovery.pdf'
    try:
        import fitz
    except ImportError:
        info = subprocess.check_output(['pdfinfo', str(pdf)], text=True)
        pages = int(next(line.split(':',1)[1] for line in info.splitlines() if line.startswith('Pages:')))
    else:
        with fitz.open(pdf) as document:
            pages = len(document)
    names = [name for name in baseline['inputs'] if name.endswith('.tex')] + ['english/s3-young-boundary-recovery.pdf']
    record.update({'bound_at': now, 'status': 'Final editorial source/PDF hashes bound; actual visual inspection evidence recorded separately.',
                   'pages': pages, 'final_inputs': {name: sha((root / name).read_bytes()) for name in names}})
    record_path.write_text(json.dumps(record, indent=2) + '\n')
    baseline.update({'time': now, 'reason': record['scope'], 'pages': pages,
                     'inputs': record['final_inputs'], 'final_editorial_record': str(record_path.relative_to(root)),
                     'unchanged': 'Mathematical statements, assumptions and proof arguments retained. Exact editorial replacements and the preceding source/PDF hashes are recorded in the final editorial record; no byte-identity claim is made for the edited passages.',
                     'native_scope': 'All reviewed article endpoints and prerequisites compiled and axiom checked; continuing coordinator actual-link verification and fresh closed-type audit passed. No aggregate repository closeout claim.'})
    (root / 'evidence/english-current.json').write_text(json.dumps(baseline, indent=2) + '\n')
    print(f'Bound the final {pages}-page PDF and exact editorial source hashes.')
