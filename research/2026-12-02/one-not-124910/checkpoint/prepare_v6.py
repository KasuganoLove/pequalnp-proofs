#!/usr/bin/env python3
"""Prepare checkpoint v6 locally. Default: plan only. --freeze requires a final checker receipt.

Never invokes Lean, starts a checker, contacts a remote, edits earlier payloads,
or includes full process traces / complete toolchain manifests.
"""
from datetime import datetime, timezone
import argparse
import copy
import hashlib
import json
import os
from pathlib import Path
import subprocess

HERE = Path(__file__).resolve().parent
P = HERE.parent
REPO = P.parent / 'pequalnp-proofs'
PREFIX = 'research/2026-12-02/one-not-124910/'
FINAL_RECEIPT = 'not-budget-assembly/submission-prep/FinalCompact124910.strict.json'
FINAL_LOG = 'not-budget-assembly/submission-prep/FinalCompact124910.strict.log'
COMPACT = 'not-budget-assembly/size-audit/FinalCompact124910.lean'
EXPECTED_SOURCE = '7364c5f998e3b736f738a89d5ad94b8f0762c915dbd7fbd52c6c02b12a233580'
EXPECTED_STATEMENT = '385d0d27bbea648c36cd5f9ae3bec1983e1143a6f54769724b6dacec22f3ce9f'


def digest(data):
    return hashlib.sha256(data).hexdigest()


def blob_sha(data):
    return hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()


def git(*args, data=None, env=None):
    return subprocess.run(['git', *args], cwd=REPO, input=data, env=env,
                          stdout=subprocess.PIPE, stderr=subprocess.PIPE, check=True).stdout


def encoded(obj):
    return (json.dumps(obj, ensure_ascii=False, indent=2)+'\n').encode()


FILES = {
    'not-budget-compute': [
        'RESOURCE_CHECKER_DIAGNOSIS_20261202.md', 'resource-checker-diagnosis.json',
        'toolchain-relocation-report.json', 'relocate_toolchain_verified.py',
        'run_resource_checker_monitored.py', 'ResourceProbe124910.after-move.log',
        'ResourceProbe124910.checker.json', 'ResourceProbe124910.checker.log',
        'ResourceProbe124910.statement.txt', 'ResourceProbe124910.lean',
        'I2047Middle-results.json', 'I2047Middle-plan.json',
        'I2047MiddleA.lean', 'I2047MiddleB.lean',
        'I2047MiddleA.build.json', 'I2047MiddleB.build.json',
        'I2047MiddleA.replay.json', 'I2047MiddleB.replay.json',
        'I2047MiddleA.replay.log', 'I2047MiddleB.replay.log',
        'env-I2047-direct-chunks/I2047DirectChunksBase.lean',
        'synth_compile.py', 'ReplayTiming.lean',
    ],
    'not-budget-compute/i2047-lane-cost': [
        'ten-lane-bench-results.json', 'ten-lane-plan-summary.json',
        'I2047TenProbeA.lean', 'I2047TenProbeB.lean',
        'I2047TenProbeA.build.json', 'I2047TenProbeB.build.json',
        'I2047TenProbeA.replay.json', 'I2047TenProbeB.replay.json',
        'I2047TenProbeA.replay.log', 'I2047TenProbeB.replay.log',
        'run_ten_lane_probes.py', 'chunk-granularity-readonly.json',
        'chunk-granularity-readonly.md',
    ],
    'not-budget-compute/budget95-lane-cost': [
        'kernel-pair-results.json', 'kernel-pair-plan.json',
        'Budget95LaneA.lean', 'Budget95LaneB.lean',
        'Budget95LaneA.build.json', 'Budget95LaneB.build.json',
        'Budget95LaneA.replay.json', 'Budget95LaneB.replay.json',
        'Budget95LaneA.replay.log', 'Budget95LaneB.replay.log',
        'run_kernel_pair.py', 'replay_probe.py',
        'rebuild_fallback.py', 'fallback-edit-spec.json', 'fallback/replacement-plan.json',
    ],
    'not-budget-assembly': [
        'run_final_checker.py', 'size-audit/compact-verification.json',
        'submission-prep/official-remote.json', 'submission-prep/official-commit-plan.json',
        'submission-prep/official-branch-base.json',
        'submission-prep/guard124910/static-guard-receipt.json',
        'submission-prep/guard124910/statement.txt',
        'submission-prep/guard124910/gap.id', 'submission-prep/guard124910/gap.kind',
        'submission-prep/guard124910/checker.kind',
        'submission-prep/guard124910/imports.txt',
        'submission-prep/guard124910/base-imports.txt',
        'submission-prep/guard124910/outside-imports.txt',
        'submission-prep/guard124910/outside-sources.txt',
        'submission-prep/guard124910/imports.json',
        'submission-prep/guard124910/closure.log',
    ],
    'checkpoint': ['prepare_v6.py'],
}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--freeze', action='store_true', help='Require a terminal whole-file receipt and write v6 payload/tree locally.')
    parser.add_argument('--optional', action='append', default=[], metavar='RELATIVE_PATH',
                        help='Include a completed lightweight fallback artifact if it exists.')
    args = parser.parse_args()
    frozen_paths = sorted(set(HERE.glob('tree-entries*.json')) | set(HERE.glob('expected-tree*.txt')) | set(HERE.glob('checkpoint-v[1-5]-report.json')))
    frozen = {str(p): digest(p.read_bytes()) for p in frozen_paths}
    remote_bytes = (HERE/'remote.json').read_bytes()
    remote = json.loads(remote_bytes)
    base_tree = remote['tree']
    assert base_tree == (HERE/'expected-tree-v5.txt').read_text().strip(), 'v6 must start from the saved v5 tree'
    actual = {}
    for record in git('ls-tree', '-r', '-z', base_tree, PREFIX).split(b'\0'):
        if record:
            meta, path = record.split(b'\t', 1)
            actual[path.decode()] = meta.split()[2].decode()
    old_status = json.loads(git('show', base_tree+':'+PREFIX+'STATUS.json'))
    assert old_status['checkpoint_version'] == 5
    selected, snapshots, missing = {}, {}, []

    def add(relative, optional=False):
        assert not Path(relative).is_absolute() and '..' not in Path(relative).parts, relative
        path = P/relative
        if not path.is_file():
            if optional:
                missing.append(relative)
                return
            raise FileNotFoundError(path)
        assert path.suffix not in {'.olean', '.ilean', '.jsonl', '.pyc'}, relative
        assert 'procdiag' not in relative and 'toolchain-relocation-manifest-' not in relative, relative
        data = path.read_bytes()
        assert len(data) < 1024*1024, 'Unexpected large artifact: '+relative
        data.decode('utf-8')
        selected[relative] = snapshots[relative] = data

    for directory, names in FILES.items():
        for name in names:
            add(directory+'/'+name)
    for relative in args.optional:
        add(relative, optional=True)

    official_remote = json.loads(selected['not-budget-assembly/submission-prep/official-remote.json'])
    assert official_remote['source_sha256'] == EXPECTED_SOURCE
    assert official_remote['source_bytes'] == 504738
    assert official_remote['one_file_diff'] == 'A\tlean/PEqualNP/Outside/V_meta_124910__k14.lean'
    diagnosis = json.loads(selected['not-budget-compute/resource-checker-diagnosis.json'])
    assert diagnosis['accepted'] and diagnosis['after']['exit_code'] == 0
    assert diagnosis['post_run_protected_bytes_equal']
    guard = json.loads(selected['not-budget-assembly/submission-prep/guard124910/static-guard-receipt.json'])
    assert guard['statement_matches_prepared_template']
    assert guard['statement_sha256'] == EXPECTED_STATEMENT
    assert guard['outside_imports'] == [] and guard['closure_verdict'] == 'GUARD OK: closure'

    # Bind all completed experimental results to the exact checked source bytes.
    middle = json.loads(selected['not-budget-compute/I2047Middle-results.json'])
    for row in middle['variants']:
        source = selected['not-budget-compute/'+row['module']+'.lean']
        assert row['compile']['exit_code'] == row['replay']['exit_code'] == 0
        assert digest(source) == row['sha256'] == row['replay']['source_sha256']
    experiments = {}
    for directory, filename in [('i2047-lane-cost','ten-lane-bench-results.json'), ('budget95-lane-cost','kernel-pair-results.json')]:
        key = 'not-budget-compute/'+directory+'/'
        result = json.loads(selected[key+filename])
        assert result['status'] == 'finished'
        assert len(result['results']) == 4 and all(r['exit_code'] == 0 for r in result['results'])
        for row in result['results']:
            if row['kind'] == 'replay':
                assert row['source_sha256'] == digest(selected[key+row['module']+'.lean'])
        experiments[directory] = result
    assert experiments['budget95-lane-cost']['source_change_applied_to_formal_candidate'] is False
    fallback_spec = json.loads(selected['not-budget-compute/budget95-lane-cost/fallback-edit-spec.json'])
    fallback_plan = json.loads(selected['not-budget-compute/budget95-lane-cost/fallback/replacement-plan.json'])
    assert fallback_spec['base_sha256'] == EXPECTED_SOURCE
    assert fallback_plan['status'] == 'isolated_source_generated_NOT_kernel_checked'
    assert fallback_plan['plain_parser']['exit_code'] == 0
    transformed = (P/COMPACT).read_text()
    assert digest(transformed.encode()) == fallback_spec['base_sha256']
    for edit in fallback_spec['edits']:
        assert transformed.count(edit['old']) == edit['expected_count']
        transformed = transformed.replace(edit['old'], edit['new'])
    assert len(transformed.encode()) == fallback_spec['result_bytes']
    assert digest(transformed.encode()) == fallback_spec['result_sha256']

    raw = (P/FINAL_RECEIPT).read_bytes() if (P/FINAL_RECEIPT).exists() else None
    receipt = json.loads(raw) if raw else None
    terminal = receipt is not None and receipt.get('status') != 'running' and isinstance(receipt.get('exit_code'), int)
    plan = dict(checkpoint_version=6, mode='plan_only' if not args.freeze else 'freeze',
                base_commit=remote['commit'], base_tree=base_tree,
                prepared_utc=datetime.now(timezone.utc).isoformat(),
                existing_selected_files=len(selected), selected_content_bytes=sum(map(len,selected.values())),
                final_receipt_path=FINAL_RECEIPT,
                final_receipt_status=receipt.get('status') if receipt else 'missing',
                final_receipt_terminal=terminal, missing_files=missing,
                pending=[] if terminal else ['Root confirmation and final whole-file checker receipt'],
                no_Lean_invoked=True, no_remote_writes=True,
                excluded=['Complete process sample arrays','Both full toolchain manifests','Native tree profiles and broad probe dumps','Oleandata and duplicate full candidate/core sources'],
                selected_files=[dict(path=p,bytes=len(b),sha256=digest(b)) for p,b in sorted(selected.items())])
    (HERE/'checkpoint-v6-plan.json').write_bytes(encoded(plan))
    if not args.freeze:
        assert all(digest(Path(p).read_bytes()) == h for p,h in frozen.items())
        print(json.dumps({k:v for k,v in plan.items() if k!='selected_files'}, ensure_ascii=False))
        return
    assert terminal, 'Full checker still running or no final receipt; v6 was not frozen.'
    outputs = [HERE/'tree-entries-v6.json', HERE/'expected-tree-v6.txt', HERE/'checkpoint-v6-report.json']
    assert not any(p.exists() for p in outputs), 'Never overwrite a frozen/partial v6 payload; review it explicitly.'
    assert receipt.get('input_and_checker_bytes_unchanged') is True
    add(FINAL_LOG)
    log = selected[FINAL_LOG].decode()
    accepted = receipt.get('accepted') is True
    assert accepted == (receipt['exit_code'] == 0 and '\nACCEPTED (check): PEqualNP.Outside.V_meta_124910__k14;' in '\n'+log)
    source_keys = [k for k in receipt['hashes_before'] if k.endswith('/PEqualNP/Outside/V_meta_124910__k14.lean')]
    assert len(source_keys) == 1 and receipt['hashes_before'][source_keys[0]] == EXPECTED_SOURCE
    compact_bytes = (P/COMPACT).read_bytes()
    assert digest(compact_bytes) == EXPECTED_SOURCE and len(compact_bytes) == 504738
    # v5 already holds the canonical complete source; include only if unexpectedly absent.
    if actual.get(PREFIX+COMPACT) != blob_sha(compact_bytes):
        add(COMPACT)
    summary = {k:v for k,v in receipt.items() if k!='records'}
    verdict_lines = [line for line in log.splitlines() if line.startswith(('ACCEPTED', 'REJECTED', 'CHECKER FAULT', 'CHECKER MEMORY'))]
    summary['terminal_verdict'] = verdict_lines[-1] if verdict_lines else None
    summary['compiler_error_locations'] = [line for line in log.splitlines() if line.startswith('error: PEqualNP/')]
    summary['result_class'] = ('accepted' if accepted else 'rejected_does_not_compile' if 'REJECTED (does-not-compile):' in log else 'completed_without_acceptance')
    records = receipt.get('records', [])
    peak = {}
    for record in records:
        for process in record.get('processes', []):
            exe = process.get('command','').split(' ')[0]
            peak[exe] = max(peak.get(exe,0), process.get('rss_kib',0))
    summary.update(raw_receipt_sha256=digest(raw), raw_receipt_bytes=len(raw),
                   raw_receipt_relative_path=FINAL_RECEIPT, process_samples_omitted=len(records),
                   sampled_peak_rss_kib_by_executable=peak,
                   source_compilation_reached_verifier='checker stage: verifier reading the built file' in log,
                   local_wall_at_most_twenty_minutes=receipt.get('seconds',float('inf'))<=1200,
                   official_runner_runtime_guarantee=False)
    summary_path='not-budget-assembly/submission-prep/FinalCompact124910.strict.summary.json'
    selected[summary_path]=encoded(summary)
    probe_raw=json.loads((P/'not-budget-compute/ResourceProbe124910.after-move.json').read_text())
    probe_summary={k:v for k,v in probe_raw.items() if k not in ['records','vmstat_before','vmstat_after']}
    probe_summary['raw_receipt_sha256']=digest((P/'not-budget-compute/ResourceProbe124910.after-move.json').read_bytes())
    selected['not-budget-compute/ResourceProbe124910.after-move.summary.json']=encoded(probe_summary)
    note = """# Checkpoint v6 additions

This increment retains the completed environment-repair diagnosis, the original True checker log and a compact receipt; the relocation script can reproduce the full local integrity manifest. Large toolchain manifests and detailed process samples are deliberately omitted.

The fixed-middle-state experiment and the two ten-lane I2047 probes are retained with their exact checked Lean sources and replay logs. The middle-state experiment was not generalized. The ten-lane probes do not establish a complete replacement certificate. Budget95's same-root 21-lane/10-lane comparison passed for both variants and reduced pure replay 10.516 to 8.302 seconds on that root; the full alternative remains unverified and was not applied to the formal candidate.

The complete experimental Lean sources can be compiled directly using the same pinned project and the already saved generic modules. The saved runners reproduce checks and replay measurements; broad native exploration dumps are unnecessary. I2047DirectChunksBase is included to close the middle-state probes' import dependency.

The optional budget95 fallback is preserved as a small rebuild_fallback.py plus seven exact text edits. It reconstructs the 504229-byte alternative from the immutable 504738-byte canonical source and verifies both SHA256 hashes, without retaining a second large source. Its PLAIN screen passed; the full fallback has not been Lean checked or applied.

The full-check runner, actual static closure guard artifacts, original checker log and summarized terminal whole-file receipt are saved. Read STATUS.json and the terminal receipt for the exact outcome. A local acceptance does not itself create an official PR or establish official-runner resource compliance. v5 retains the canonical 504738-byte candidate and all mathematical source dependencies unchanged.
"""
    selected['checkpoint/V6_ADDITIONS.md']=note.encode()
    status=copy.deepcopy(old_status)
    status.update(checkpoint_version=6,checkpoint_utc=plan['prepared_utc'],
                  base_commit=remote['commit'],base_tree=base_tree,
                  official_pr_submitted=bool(official_remote.get('pr_created',False)),
                  official_submission_branch=official_remote,
                  status='research-only checkpoint; full compact local checker '+summary['result_class'],
                  environment_repair=dict(original_checker_True_probe_accepted=True,toolchain_contents_unchanged=True,
                                          shmem_freed_kib=diagnosis['relocation']['shmem_before_kib']-diagnosis['relocation']['shmem_after_kib'],
                                          true_probe_wall_seconds=diagnosis['after']['seconds'],true_probe_peak_rss_kib=diagnosis['after']['maxrss_kib']),
                  wholefile_receipt=summary_path,
                  budget95_fallback=dict(source_sha256=fallback_spec['result_sha256'],source_bytes=fallback_spec['result_bytes'],
                                         full_Lean_checked=False,applied_to_formal_candidate=False,
                                         rebuild_script='not-budget-compute/budget95-lane-cost/rebuild_fallback.py',
                                         edit_spec='not-budget-compute/budget95-lane-cost/fallback-edit-spec.json'),
                  experimental_results=dict(I2047_middle='modest one-slice speedup; source cost too high; not generalized',
                                            I2047_ten_lanes='two slices checked; whole alternative not checked or adopted',
                                            Budget95_ten_lanes='same complete root checked for both variants; 21.05 percent pure replay reduction; full alternative not checked or adopted'),
                  files=[dict(path=p,bytes=len(b),sha256=digest(b)) for p,b in sorted(selected.items())])
    status['final_compact'].update(full_single_file_compile_passed=summary['source_compilation_reached_verifier'],
                                  full_strict_checker_passed=accepted,
                                  strict_seconds=receipt.get('seconds'),strict_exit_code=receipt['exit_code'],
                                  official_runner_runtime_guarantee=False)
    status['verified'] += ['Byte-preserving toolchain relocation and successful original True checker baseline.']
    if accepted:
        status['verified'].append('Complete compact source accepted by the unchanged local official checker; no official-runner guarantee inferred.')
    status['pending']=([] if accepted else ['Full compact source still needs a successful complete checker run.'])+(['Official PR acceptance.'] if official_remote.get('pr_created') else ['Official PR submission and acceptance.'])
    status['runtime_risk']='See terminal whole-file receipt and resource-checker-diagnosis.json; local completion is not an official-runner timing guarantee.'
    selected['STATUS.json']=encoded(status)
    entries=[];unchanged=[]
    for relative,data in sorted(selected.items()):
        path=PREFIX+relative
        if actual.get(path)==blob_sha(data):unchanged.append(relative)
        else:entries.append(dict(path=path,mode='100644',type='blob',content=data.decode()))
    # Snapshot consistency checks do not touch any earlier checkpoint or run a build.
    assert (P/FINAL_RECEIPT).read_bytes()==raw,'Final receipt changed during snapshot'
    assert (HERE/'remote.json').read_bytes()==remote_bytes,'Remote pointer changed during snapshot'
    for relative,data in snapshots.items():assert (P/relative).read_bytes()==data,'Artifact changed: '+relative
    assert all(digest(Path(p).read_bytes())==h for p,h in frozen.items()),'Earlier checkpoint changed'
    private_env=os.environ.copy();private_env['GIT_INDEX_FILE']=str(HERE/'git-index-v6')
    git('read-tree',base_tree,env=private_env)
    updates=[]
    for e in entries:
        b=e['content'].encode();sha=git('hash-object','-w','--stdin',data=b).decode().strip()
        assert sha==blob_sha(b)
        updates.append(f"100644 blob {sha}\t{e['path']}\0".encode())
    git('update-index','-z','--index-info',data=b''.join(updates),env=private_env)
    tree=git('write-tree',env=private_env).decode().strip()
    diff=git('diff-tree','--no-commit-id','--name-only','-r','-z',base_tree,tree).split(b'\0')
    assert sorted(p.decode() for p in diff if p)==sorted(e['path'] for e in entries)
    payload=encoded(entries)
    report=dict(checkpoint_version=6,prepared_utc=plan['prepared_utc'],base_commit=remote['commit'],base_tree=base_tree,
                expected_tree=tree,entries=len(entries),content_bytes=sum(len(e['content'].encode()) for e in entries),
                payload_bytes=len(payload),payload_sha256=digest(payload),selected_files=len(selected),unchanged_files_skipped=len(unchanged),
                full_checker_accepted=accepted,full_checker_exit_code=receipt['exit_code'],full_checker_seconds=receipt.get('seconds'),
                no_Lean_invoked=True,remote_writes_performed=False,previous_checkpoints_unchanged=True,
                changed_paths=[e['path'][len(PREFIX):] for e in entries])
    for path,data in zip(outputs,[payload,(tree+'\n').encode(),encoded(report)]):
        with path.open('xb') as f:f.write(data)
    print(json.dumps({k:v for k,v in report.items() if k!='changed_paths'},ensure_ascii=False))


if __name__=='__main__':
    main()
