#!/usr/bin/env python3
"""Prepare the local v5 research payload and expected Git tree; never publish."""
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
for name in ['tree-entries.json', 'tree-entries-v2.json', 'tree-entries-v3.json', 'tree-entries-v4.json']:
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


visit(P/'not-budget-compute/ExactFinal124910.lean')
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
    'checkpoint': ['prepare_v5.py'],
}

extras['not-budget-compute'] += [
    'ExactFinal124910.lean', 'AuditExactFinal124910.lean',
    'Root4055Main-completion.json', 'ReplayTiming.lean',
    'ReplayTiming-I3927-v2.json', 'ReplayTiming-I3927-v2.log',
    'runtime-risk-20261202.json', 'RUNTIME_RISK_20261202.md',
    'I3927PrecomputeA.lean', 'I3927PrecomputeB.lean',
    'I3927PrecomputeA.build.json', 'I3927PrecomputeB.build.json',
    'I3927PrecomputeA.replay.json', 'I3927PrecomputeB.replay.json',
    'I3927PrecomputeA.replay.log', 'I3927PrecomputeB.replay.log',
    'I3927Precompute-results.json', 'I3927Precompute-plan.json',
    'prepare_i3927_precompute_bench.py', 'run_i3927_precompute_bench.py',
    'precompute-middle-state.cpp', 'env-proper-scope-reuse-summary.json',
]
extras['not-budget-assembly'] += [
    'compact_sources.py', 'rebuild-inputs124910.json', 'REBUILD_CHECKPOINT_124910.md',
    'size-audit/FinalCompact124910.lean', 'size-audit/compact-verification.json',
    'size-audit/source-size-report.json',
    'size-audit/SharedCompactCore124910.build.json',
    'size-audit/AuditSharedCompactCore.lean', 'size-audit/AuditSharedCompactCore.build.json',
    'size-audit/AuditSharedCompactCore.build.log',
    'size-audit/CompactNumeric3543.lean', 'size-audit/CompactNumeric3543.build.json',
    'size-audit/AuditCompactNumeric3543.lean', 'size-audit/AuditCompactNumeric3543.build.json',
    'size-audit/AuditCompactNumeric3543.build.log',
    'submission-prep/pr-title124910.txt', 'submission-prep/pr-body124910.md',
    'submission-prep/L-meta-124910-k14.statement.lean',
    'submission-prep/submission-record124910.md', 'submission-prep/trusted-base-comparison.json',
]
extras['dependency-pruning'] = ['prune_baseline.py']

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
compact = json.loads((P/'not-budget-assembly/size-audit/compact-verification.json').read_text())
compact_data = selected['not-budget-assembly/size-audit/FinalCompact124910.lean']
assert len(compact_data) == 504738 and digest(compact_data) == compact['sha256']
assert compact['static_compliance']['static_checks_pass']
assert compact['static_compliance']['official_plain_read']['exit_code'] == 0
assert compact['full_single_file_kernel_checked'] is False
for module in ['ExactFinal124910','AuditExactFinal124910','FinalProjectionCertificates',
               'AuditFinalProjectionCertificates','Root4055MainBundle','Root4055MainFinal','AuditRoot4055Main']:
    assert json.loads((P/'not-budget-compute'/(module+'.build.json')).read_text())['exit_code'] == 0
exact_audit = (P/'not-budget-compute/AuditExactFinal124910.log').read_text()
assert 'depends on axioms: [propext, Classical.choice, Quot.sound]' in exact_audit
assert 'sorryAx' not in exact_audit
ab = json.loads((P/'not-budget-compute/I3927Precompute-results.json').read_text())
assert ab['status'] == 'both_kernel_checked_no_speedup_do_not_generalize'
assert all(row['compile']['exit_code'] == 0 and row['replay']['exit_code'] == 0 for row in ab['rows'])
status = dict(
    status='research-only checkpoint; all fifteen modular projection certificates and the exact-value template kernel-checked; compact whole-file strict check pending',
    task='L-meta-124910', candidate_value=14, checkpoint_version=5,
    checkpoint_utc=captured_utc, official_pr_submitted=False,
    base_commit=remote['commit'], base_tree=base_tree,
    projection_certificates=dict(total=15, checked=15, pending=[]),
    exact_template=dict(module='ExactFinal124910',
                        theorem='PEqualNP.Research.OneNot124910.exact_minimum_fourteen',
                        kernel_checked=True, axioms=['propext','Classical.choice','Quot.sound']),
    final_compact=dict(path='not-budget-assembly/size-audit/FinalCompact124910.lean',
                       bytes=len(compact_data), sha256=digest(compact_data),
                       only_import='PEqualNP.Defs', static_PLAIN_passed=True,
                       full_single_file_compile_passed=False,
                       full_strict_checker_passed=False),
    verified=[
        'All fifteen modular projection certificates and their full 56-root coverage.',
        'Root4055 scoped dependencies, main bundle, final branch and standard-axiom audit.',
        'FinalProjectionCertificates.no_thirteen_with_one_not and the exact posted template instantiated at 14.',
        'ExactFinal124910 uses only propext, Classical.choice, Quot.sound.',
        'The shared compact core and one transformed 29-node numerical module, with standard-axiom audits.',
        'The 504738-byte complete candidate passes size, import, namespace, scoped-option and official static PLAIN checks.',
    ],
    pending=[
        'Complete FinalCompact124910 single-file compilation.',
        'Complete strict official checker, including kernel replay, within the resource limit.',
        'Official PR submission and acceptance.',
    ],
    completed_experiments=dict(I3927_precompute_AB='both kernel checked; no total speedup; not generalized',
                                proper_scope_reuse='about 1.07 percent of total native calls; analysis only; not applied'),
    runtime_risk='Measured I3927 replay is nearly as expensive as its compile. Component compile success is not an official runtime guarantee; see runtime-risk-20261202.json.',
    no_native_result_used_as_Lean_proof=True,
    import_closure=dict(root='not-budget-compute/ExactFinal124910.lean',
                        local_modules=[p.relative_to(P).as_posix() for p in closure],
                        external_imports=sorted(external)),
    reconstruction='Save one canonical full compact source plus source closure, assembler, compaction transformer, baseline pruner and public rebuild inputs. Large static variants and duplicate core source are omitted.',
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

payload = HERE/'tree-entries-v5.json'
payload.write_text(json.dumps(entries, ensure_ascii=False, indent=2)+'\n')
private_env = os.environ.copy()
private_env['GIT_INDEX_FILE'] = str(HERE/'git-index-v5')
git('read-tree', base_tree, env=private_env)
updates = []
for entry in entries:
    sha = git('hash-object', '-w', '--stdin', data=entry['content'].encode()).decode().strip()
    assert sha == blob_sha(entry['content'].encode())
    updates.append(f"100644 blob {sha}\t{entry['path']}\0".encode())
git('update-index', '-z', '--index-info', data=b''.join(updates), env=private_env)
tree = git('write-tree', env=private_env).decode().strip()
(HERE/'expected-tree-v5.txt').write_text(tree+'\n')
report = dict(checkpoint_version=5, prepared_utc=captured_utc,
              base_commit=remote['commit'], base_tree=base_tree, expected_tree=tree,
              payload=str(payload), payload_bytes=payload.stat().st_size,
              entries=len(entries), content_bytes=sum(len(e['content'].encode()) for e in entries),
              selected_files=len(selected), unchanged_files_skipped=len(unchanged),
              closure_modules=len(closure), projection_certificates_checked=15,
              projection_certificates_total=15, root4055='kernel_checked',
              excluded_stale_receipts=excluded_stale_receipts,
              remote_writes_performed=False,
              changed_paths=[e['path'][len(PREFIX):] for e in entries])
(HERE/'checkpoint-v5-report.json').write_text(json.dumps(report, indent=2)+'\n')
print(json.dumps({k:v for k,v in report.items() if k != 'changed_paths'}))
