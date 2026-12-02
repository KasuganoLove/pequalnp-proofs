#!/usr/bin/env python3
"""Observe the unmodified official checker on the exact submission bytes."""
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import resource
import signal
import subprocess
import time

WORK = Path('/workspace/scratch/911358bbbac2')
REPO = WORK / 'pequalnp-proofs'
OUT = WORK / 'pnp-dec2/not-budget-assembly/submission-prep'
SOURCE = REPO / 'lean/PEqualNP/Outside/V_meta_124910__k14.lean'
STATEMENT = OUT / 'guard124910/statement.txt'
LOG = OUT / 'FinalCompact124910.strict.log'
RECEIPT = OUT / 'FinalCompact124910.strict.json'
STOP = OUT / 'FinalCompact124910.strict.stop'
assert not STOP.exists(), 'A prior stop request must be reviewed before starting.'
assert not RECEIPT.exists(), 'Preserve each full-check receipt; do not overwrite it.'
digest = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
assert digest(SOURCE) == '7364c5f998e3b736f738a89d5ad94b8f0762c915dbd7fbd52c6c02b12a233580'
assert digest(STATEMENT) == '385d0d27bbea648c36cd5f9ae3bec1983e1143a6f54769724b6dacec22f3ce9f'
frozen = [SOURCE, STATEMENT, REPO / 'tools/check-lean.mjs',
          REPO / 'tools/check-lean-memory.mjs', REPO / 'tools/build.sh',
          REPO / 'lean/CheckLemma.lean', REPO / 'lean/lakefile.toml',
          REPO / 'lean/lake-manifest.json', REPO / 'lean/lean-toolchain',
          REPO / 'lean/.lake/build/bin/checklemma']
before = {str(p): digest(p) for p in frozen}
env = {k: v for k, v in os.environ.items()
       if not k.startswith(('LEAN_', 'LAKE_')) and k != 'ELAN_TOOLCHAIN'}
env['PATH'] = '/home/agent/.elan/bin:/workspace/scratch/911358bbbac2/lean-setup/bin:' + env.get('PATH', '')
env['LAKE_ARTIFACT_CACHE'] = 'false'
args = ['node', str(REPO / 'tools/check-lean.mjs'), str(SOURCE), str(STATEMENT), 'check']
hz = os.sysconf('SC_CLK_TCK')
records = []
started = time.monotonic()
started_utc = datetime.now(timezone.utc).isoformat()
reason = None

def read(path):
    try:
        return Path(path).read_text()
    except OSError:
        return ''

def process_info(pid):
    status = dict(s.split(':', 1) for s in read(f'/proc/{pid}/status').splitlines() if ':' in s)
    if not status:
        return None
    stat = read(f'/proc/{pid}/stat')
    parts = stat[stat.rfind(')') + 2:].split()
    io = dict(s.split(':', 1) for s in read(f'/proc/{pid}/io').splitlines() if ':' in s)
    return {'pid': pid, 'command': read(f'/proc/{pid}/cmdline').replace('\0', ' ').strip(),
            'rss_kib': int(status.get('VmRSS', '0 kB').split()[0]),
            'cpu_seconds': round((int(parts[11]) + int(parts[12])) / hz, 3) if len(parts) > 12 else None,
            'major_faults': int(parts[9]) if len(parts) > 12 else None,
            'read_bytes': int(io.get('read_bytes', 0))}

def group_info(root_pid):
    result = []
    for path in Path('/proc').iterdir():
        if not path.name.isdigit():
            continue
        pid = int(path.name)
        try:
            same = os.getpgid(pid) == root_pid
        except OSError:
            same = False
        if same:
            info = process_info(pid)
            if info:
                result.append(info)
    return result

base = {'purpose': 'Full candidate checked with the original official checker',
        'task': 'L-meta-124910', 'value': 14, 'started_utc': started_utc,
        'command': args, 'source_bytes': SOURCE.stat().st_size, 'hashes_before': before}

with LOG.open('w') as output:
    child = subprocess.Popen(args, cwd=REPO, env=env, stdin=subprocess.DEVNULL,
                             stdout=output, stderr=subprocess.STDOUT, start_new_session=True)
    last = 0
    try:
        while child.poll() is None:
            time.sleep(1)
            elapsed = time.monotonic() - started
            if STOP.exists():
                reason = 'requested_stop_of_this_check'
                break
            if elapsed > 5400:
                reason = '90_minute_observation_timeout'
                break
            if elapsed - last < 30:
                continue
            last = elapsed
            processes = group_info(child.pid)
            stage_lines = [s for s in read(LOG).splitlines() if s.startswith('checker stage:')]
            record = {'seconds': round(elapsed, 3), 'processes': processes,
                      'last_stage': stage_lines[-1] if stage_lines else None}
            records.append(record)
            RECEIPT.write_text(json.dumps(dict(base, status='running', records=records), indent=2) + '\n')
            print(json.dumps({'seconds': round(elapsed, 1), 'stage': record['last_stage'],
                              'processes': [{'pid': x['pid'], 'exe': x['command'].split(' ')[0],
                                             'cpu_seconds': x['cpu_seconds'],
                                             'rss_gib': round(x['rss_kib'] / 1048576, 3),
                                             'read_gib': round(x['read_bytes'] / 1073741824, 3)}
                                            for x in processes]}), flush=True)
    except KeyboardInterrupt:
        reason = 'interrupted_this_check'
    finally:
        if child.poll() is None:
            try:
                os.killpg(child.pid, signal.SIGTERM)
            except ProcessLookupError:
                pass
            try:
                child.wait(timeout=5)
            except subprocess.TimeoutExpired:
                try:
                    os.killpg(child.pid, signal.SIGKILL)
                except ProcessLookupError:
                    pass
                child.wait()
        else:
            child.wait()

usage = resource.getrusage(resource.RUSAGE_CHILDREN)
after = {str(p): digest(p) for p in frozen}
log_text = LOG.read_text()
result = dict(base, status='finished' if reason is None else reason,
              exit_code=child.returncode, seconds=time.monotonic() - started,
              cpu_user=usage.ru_utime, cpu_system=usage.ru_stime, maxrss_kib=usage.ru_maxrss,
              hashes_after=after, input_and_checker_bytes_unchanged=before == after,
              records=records,
              accepted=child.returncode == 0 and '\nACCEPTED' in '\n' + log_text)
RECEIPT.write_text(json.dumps(result, indent=2) + '\n')
print(json.dumps({k: v for k, v in result.items()
                  if k not in ['records', 'hashes_before', 'hashes_after']}), flush=True)
print('LOG_TAIL\n' + log_text[-14000:], flush=True)
