#!/usr/bin/env python3
"""Project-local Codex launcher: owner-selected model and three process slots."""
import datetime
import fcntl
import json
import os
from pathlib import Path
import signal
import subprocess
import sys
import time

root = Path(__file__).resolve().parent.parent
slots = root / '.lake' / 'codex-worker-slots'
slots.mkdir(parents=True, exist_ok=True)

def older_waiter_exists():
    """Keep new calls from overtaking an older call waiting for a slot.

    Active launchers already have a child and do not enter this queue.
    Inspecting the exact script argument also supports launchers that started
    before this fairness rule was installed; their calls need not restart.
    """
    script = os.fsencode(str(Path(__file__).resolve()))
    own_pid = os.getpid()
    try:
        own_start = int(Path(f'/proc/{own_pid}/stat').read_text().rsplit(')', 1)[1].split()[19])
    except (OSError, ValueError, IndexError):
        return False
    for proc in Path('/proc').iterdir():
        if not proc.name.isdecimal() or int(proc.name) == own_pid:
            continue
        try:
            if script not in (proc / 'cmdline').read_bytes().split(b'\0'):
                continue
            start = int((proc / 'stat').read_text().rsplit(')', 1)[1].split()[19])
            if (start, int(proc.name)) >= (own_start, own_pid):
                continue
            if not (proc / 'task' / proc.name / 'children').read_text().strip():
                return True
        except (OSError, ValueError, IndexError):
            continue
    return False

handle = None
while handle is None:
    if older_waiter_exists():
        time.sleep(0.25)
        continue
    reservation_file = root / '.lake' / 'codex-worker-reservations.json'
    try:
        reserved = json.loads(reservation_file.read_text())['count']
    except FileNotFoundError:
        reserved = 0
    if type(reserved) is not int or not 0 <= reserved <= 2:
        raise ValueError('Assistant reservations must leave at least one native worker slot')
    for index in range(3 - reserved):
        candidate = (slots / f'{index}.lock').open('a+')
        try:
            fcntl.flock(candidate, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError:
            candidate.close()
            continue
        handle = candidate
        slot = index
        break
    if handle is None:
        time.sleep(0.25)

args = sys.argv[1:]
for index, arg in enumerate(args[:-1]):
    if arg in ('--model', '-m'):
        args[index + 1] = 'gpt-6.1-sol'
real_codex = os.environ.get('S3_REAL_CODEX', '/home/lazyinspirit/.local/bin/codex')
record = {'time': datetime.datetime.now(datetime.timezone.utc).isoformat(),
          'pid': os.getpid(), 'slot': slot,
          'model': 'gpt-6.1-sol', 'reasoning_effort': 'high',
          'automatic_compaction_tokens': 500000}
log = root / 'evidence' / 'worker-launches.jsonl'
log.parent.mkdir(parents=True, exist_ok=True)
with log.open('a') as output:
    fcntl.flock(output, fcntl.LOCK_EX)
    output.write(json.dumps(record) + '\n')
    output.flush()
# An optional project-local note is a supervisor prompt, never a graph rewrite.
# It is scoped to the continuing coordinator's final verification phase.
guidance = None
if '--cd' in args:
    task_directory = Path(args[args.index('--cd') + 1])
    context_path = task_directory / 'context.json'
    note_path = root / '.lake' / 'coordinator-verification-guidance.txt'
    if context_path.exists() and note_path.exists():
        context = json.loads(context_path.read_text())
        if context.get('phase') == 'verify' and context.get('input', {}).get('directory') == str(root):
            guidance = note_path.read_bytes()
payload = (sys.stdin.buffer.read() + b'\n\n' + guidance) if guidance is not None else None
child = subprocess.Popen([real_codex, *args], stdin=subprocess.PIPE if payload is not None else None)

def forward(signum, _frame):
    if child.poll() is None:
        child.send_signal(signum)

signal.signal(signal.SIGTERM, forward)
signal.signal(signal.SIGINT, forward)
try:
    if payload is not None:
        child.stdin.write(payload)
        child.stdin.close()
    sys.exit(child.wait())
finally:
    handle.close()
