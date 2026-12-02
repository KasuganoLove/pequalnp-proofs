#!/usr/bin/env python3
"""Prepare the local v4 research payload and expected Git tree; never publish."""
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess

HERE = Path(__file__).resolve().parent
P = HERE.parent
REPO = P.parent / 'pequalnp-proofs'
PREFIX = 'research/2026-12-02/one-not-124910/'


def digest(data):
    return hashlib.sha256(data).hexdigest()


def blob_sha(data):
    return hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()


def git(*args, data=None, env=None):
    return subprocess.run(['git', *args], cwd=REPO, input=data, env=env,
                          stdout=subprocess.PIPE, stderr=subprocess.PIPE, check=True).stdout


remote = json.loads((HERE/'remote.json').read_text())
base_tree = remote['tree']
previous = {}
for name in ['tree-entries.json', 'tree-entries-v2.json', 'tree-entries-v3.json']:
    for entry in json.loads((HERE/name).read_text()):
        previous[entry['path']] = entry
actual = {}
for record in git('ls-tree', '-r', '-z', base_tree, PREFIX).split(b'\0'):
    if not record:
        continue
    meta, path = record.split(b'\t', 1)
    actual[path.decode()] = meta.split()[2].decode()
for path, entry in previous.items():
    expected = blob_sha(entry['content'].encode()) if 'content' in entry else entry.get('sha')
    assert actual.get(path) == expected, path

all_lean = list(P.rglob('*.lean'))
by_stem = {}
for path in all_lean:
    by_stem.setdefault(path.stem, []).append(path)
priority = [P/'not-budget', P/'not-budget-compute', P/'upper124910']


def resolve(name):
    for directory in priority:
        path = directory/(name.replace('.', '/')+'.lean')
        if path.exists():
            return path
    found = by_stem.get(name, [])
    if len(found) > 1:
        raise RuntimeError('Ambiguous module '+name)
    return found[0] if found else None


selected = {}
reasons = {}


def add(path, reason):
    path = path.resolve()
    if not path.is_file():
        raise FileNotFoundError(path)
    relative = path.relative_to(P).as_posix()
    if path.suffix in ['.olean', '.ilean', '.jsonl'] or 'probes' in path.name:
        raise ValueError('Forbidden checkpoint payload '+relative)
    data = path.read_bytes()
    data.decode('utf-8')
    selected[relative] = data
    reasons.setdefault(relative, []).append(reason)


visited = set()
closure = []
external = set()


def visit(path):
    if path in visited:
        return
    visited.add(path)
    add(path, 'FinalProjectionCertificates local import closure')
    for line in re.findall(r'^import\s+([^\n]+)', selected[path.relative_to(P).as_posix()].decode(), re.M):
        for name in line.split():
            child = resolve(name)
            if child:
                visit(child)
            else:
                external.add(name)
    closure.append(path)


visit(P/'not-budget-compute/FinalProjectionCertificates.lean')
assert external == {'PEqualNP.Defs'}, external

extras = {
    'not-budget-compute': [
        'AuditEnvBudget95.lean', 'AuditEnvRestrictedI2007.lean',
        'AuditI2047CriticalFinal.lean', 'AuditOfficialRestricted.lean',
        'AuditFinalProjectionCertificates.lean', 'AuditRoot4055Main.lean',
        'I2007Old137Replacement.lean',
        'EnvBudget95Subs.lean', 'EnvBudget95Case.lean',
        'EnvBudget95Subs.generation.json', 'EnvBudget95Bundle.bundle.json',
        'env-budget95-completion.json', 'env-budget95-selfcontained-dag.json',
        'env-budget95-lean-names.json', 'env-i2007-scoped-replacement.json',
        'env-pruned-restricted-dag.json',
        'I2047-critical-completion.json', 'official2047-all-scoped-dag.json',
        'official2007-old137-scoped-dag.json',
        'Root4055ScopedSubs.generation.json', 'official4055-all-scoped-dag.json',
        'Root4055MainBundle.bundle.json', 'Root4055Main-prepared.json',
        'Root4055Main-native-receipt.json', 'root4055-pruned-dag.json',
        'official3543-all-scoped-dag.json', 'official3927-pruned-dag.json',
        'synth-I2047-pruned-dag.json', 'budget95-pruned-dag.json',
        'generate_input_chunks.py', 'compile_input_chunks.py', 'bundle_input_chunks.py',
        'generate_official_ni_dag.py', 'scope_checked_ni_dag.py',
        'prepare_root4055_main.py', 'bench_kernel.py', 'env-convert-budget95-old.py',
        'env-budget-input-tree.cpp', 'budget_search_allowed.cpp', 'budget_search_allowed_wide.cpp',
        'freeze_prune_input_dag.py', 'optimize_input_dag.py',
        'official-freeze-prune-fixed-main.py', 'official-optimize-input-dag.py',
        'synth-critical-six-projections.py', 'synth-critical-transports.py', 'synth_compile.py',
    ],
    'not-budget-assembly': [
        'assemble124910.py', 'assemble124910_ni.py', 'measure_complete_sources.py',
    ],
    'checkpoint': ['prepare_v4.py'],
}
for directory, names in extras.items():
    for name in names:
        add(P/directory/name, 'current proof receipt, frozen recipe, or generator')

for name in ['manifest.json', 'compile-receipts.json']:
    add(P/'not-budget-compute/env-i2007-main-chunks'/name, 'checked I2007 bounded numerical proof plan')
for dirname in ['env-budget95-main-chunks', 'root4055-main-chunks']:
    add(P/'not-budget-compute'/dirname/'manifest.json', 'bounded numerical proof plan; bundle is canonical source')

excluded_stale_receipts = []
for relative in list(selected):
    path = P/relative
    if path.suffix != '.lean':
        continue
    if path.stem in ['Root4055MainBundle', 'Root4055MainFinal', 'FinalProjectionCertificates']:
        continue  # The requested v4 snapshot intentionally stops at 14/15 certificates.
    receipt = path.with_suffix('.build.json')
    if not receipt.exists():
        continue
    record = json.loads(receipt.read_text())
    if record.get('exit_code') != 0:
        continue
    if record.get('source_sha256') and record['source_sha256'] != digest(selected[relative]):
        excluded_stale_receipts.append(receipt.relative_to(P).as_posix())
        continue
    add(receipt, 'current successful Lean build receipt')
    if path.stem.startswith('Audit'):
        for suffix in ['.log', '.build.log']:
            log = path.with_suffix(suffix)
            if log.exists() and 0 < log.stat().st_size < 20000:
                add(log, 'actual axiom audit output')

captured_utc = datetime.now(timezone.utc).isoformat()
source_records = [dict(path=p, bytes=len(data), sha256=digest(data), reasons=reasons[p])
                  for p, data in sorted(selected.items())]
status = dict(
    status='research-only checkpoint; 14 of 15 projection certificates checked; Root4055 pending kernel checking',
    task='L-meta-124910', candidate_value=14, checkpoint_version=4,
    checkpoint_utc=captured_utc, official_pr_submitted=False,
    base_commit=remote['commit'], base_tree=base_tree,
    projection_certificates=dict(total=15, checked=14, pending=['Root4055 / I2007 / M33814345695 / K12 / budget1']),
    verified=[
        'Generic NOT-budget, restricted-input, projection, and mixed-root soundness modules.',
        'Enumeration of all 56 roots and their coverage by the conditional 15-certificate table.',
        'I2007 main certificate; its last old numerical reference was replaced by a checked scoped certificate.',
        'I3543, I3927, and the seven-case RootSmallCertificates bundle.',
        'I2047 complete projection branch, including the four transports and both remaining direct roots.',
        'Budget95 main M16106189775 K9 and row-swap mirror M3994575 K9, with NOT budget 1.',
        'Budget95 and updated I2007 main/triangle axiom audits report only propext, Classical.choice, Quot.sound.',
    ],
    pending=[
        'Root4055 main-bundle kernel checking and final branch assembly; its scoped dependency receipt is included separately when available.',
        'FinalProjectionCertificates and the final flattened official submission have not been certified in this snapshot.',
        'Official PR submission and acceptance remain pending.',
    ],
    no_native_result_used_as_Lean_proof=True,
    import_closure=dict(root='not-budget-compute/FinalProjectionCertificates.lean',
                        local_modules=[p.relative_to(P).as_posix() for p in closure],
                        external_imports=sorted(external)),
    receipt_entries=['not-budget-compute/I2047-critical-completion.json',
                     'not-budget-compute/env-budget95-completion.json',
                     'not-budget-compute/env-i2007-scoped-replacement.json'],
    excluded_stale_receipts=excluded_stale_receipts,
    files=source_records,
)
selected['STATUS.json'] = (json.dumps(status, ensure_ascii=False, indent=2)+'\n').encode()

entries = []
unchanged = []
for relative, data in sorted(selected.items()):
    path = PREFIX+relative
    old = previous.get(path)
    if old is not None and actual.get(path) == blob_sha(data):
        unchanged.append(relative)
        continue
    entries.append(dict(path=path, mode='100644', type='blob', content=data.decode()))

# Ensure the source snapshot did not race a concurrent editor.
for relative, data in selected.items():
    if relative != 'STATUS.json':
        assert (P/relative).read_bytes() == data, 'Changed during snapshot: '+relative
assert json.loads((HERE/'remote.json').read_text())['tree'] == base_tree

payload = HERE/'tree-entries-v4.json'
payload.write_text(json.dumps(entries, ensure_ascii=False, indent=2)+'\n')
private_env = os.environ.copy()
private_env['GIT_INDEX_FILE'] = str(HERE/'git-index-v4')
git('read-tree', base_tree, env=private_env)
updates = []
for entry in entries:
    sha = git('hash-object', '-w', '--stdin', data=entry['content'].encode()).decode().strip()
    assert sha == blob_sha(entry['content'].encode())
    updates.append(f"100644 blob {sha}\t{entry['path']}\0".encode())
git('update-index', '-z', '--index-info', data=b''.join(updates), env=private_env)
tree = git('write-tree', env=private_env).decode().strip()
(HERE/'expected-tree-v4.txt').write_text(tree+'\n')
report = dict(checkpoint_version=4, prepared_utc=captured_utc,
              base_commit=remote['commit'], base_tree=base_tree, expected_tree=tree,
              payload=str(payload), payload_bytes=payload.stat().st_size,
              entries=len(entries), content_bytes=sum(len(e['content'].encode()) for e in entries),
              selected_files=len(selected), unchanged_files_skipped=len(unchanged),
              closure_modules=len(closure), projection_certificates_checked=14,
              projection_certificates_total=15, root4055='pending',
              excluded_stale_receipts=excluded_stale_receipts,
              remote_writes_performed=False,
              changed_paths=[e['path'][len(PREFIX):] for e in entries])
(HERE/'checkpoint-v4-report.json').write_text(json.dumps(report, indent=2)+'\n')
print(json.dumps({k:v for k,v in report.items() if k != 'changed_paths'}))
