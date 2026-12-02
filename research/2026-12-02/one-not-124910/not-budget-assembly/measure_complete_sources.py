#!/usr/bin/env python3
"""Measure a real flattened source closure, separately from kernel verification."""
import argparse
import hashlib
import json
import re
import subprocess
from pathlib import Path

import assemble124910_ni as ni
import compact_sources as compact

ap = argparse.ArgumentParser(description=__doc__)
ap.add_argument('--extra-root',action='append',default=[])
ap.add_argument('--official-final',action='store_true',
                help='Emit the exact official theorem using the assembled checked-certificate lemma')
args = ap.parse_args()
A = ni.shared
P = ni.WORKSPACE / 'pnp-dec2'
OUT = Path(__file__).resolve().parent / 'size-audit'
OUT.mkdir(exist_ok=True)
files = {}
for directory in [P/'not-budget',P/'not-budget-compute']:
    for path in directory.rglob('*.lean'):
        files.setdefault(path.stem,[]).append(path)
core_names = {Path(x).stem for x in ni.MODULES}
core_names.add('Baseline125422')
roots = ['RootSmallCertificates','OfficialRestrictedI3543','OfficialRestrictedI3927',
         'EnvRestrictedI2007Case','I2047CriticalFinal','Root4055ScopedSubs',
         'EnvBudget95Bundle','TenProjectionCertificates','FinalProjectionCertificates'] + args.extra_root
ordered = []
seen = set(core_names)
active = set()

def visit(name):
    if name in seen or name.startswith('PEqualNP.Defs'):
        return
    if name in active:
        raise ValueError('Source import cycle: '+name)
    paths = files.get(name,[])
    if len(paths) != 1:
        raise ValueError((name,paths))
    path = paths[0]
    active.add(name)
    for dep in re.findall(r'^import\s+(\S+)\s*$',path.read_text(),re.M):
        if name == 'BudgetRowSymmetry' and dep == 'RowSymmetry':
            continue  # Only buildN_map is retained from this module.
        visit(dep)
    active.remove(name)
    seen.add(name)
    ordered.append(path)

for name in roots:
    visit(name)
row = json.loads((P/'lease-L-meta-124910.json').read_text())['gap']
template = row['template'].replace('@@VALUE@@','14')
baseline,_ = ni.prune_baseline((ni.WORKSPACE/'dec2-V_meta_125422__k13.lean').read_text(),set())
baseline,legacy = ni.strip_legacy_search_proofs(baseline)
chunks = [('baseline',baseline)]
for module in ni.MODULES:
    path = ni.WORKSPACE/module
    chunks.append((str(path.relative_to(P)),ni.minimal_module(path,path.read_text())))
for path in ordered:
    chunks.append((str(path.relative_to(P)),ni.minimal_module(path,path.read_text())))
chunks += [('upper14',ni.upper_prelude()),('conditional_exact14',ni.helper_proof(template,True))]
for _,body in chunks:
    for ns in re.findall(r'^namespace (PEqualNP\.Research\.[A-Za-z0-9_.]+)\s*$',body,re.M):
        if ns not in A.MAPPINGS:
            A.MAPPINGS[ns] = A.TARGET+'.'+ns.removeprefix('PEqualNP.Research.')
rendered = [(name,ni.rendered_module(body)) for name,body in chunks]
prefix = 'import PEqualNP.Defs\n\nnamespace '+A.TARGET+'\n\n'
suffix = '\nend '+A.TARGET+'\n'
raw = prefix+'\n'.join(body for _,body in rendered)+suffix
short_body = '\n'.join(body.replace(A.TARGET+'.','') for _,body in rendered)
short = prefix+short_body+suffix
merged = short
for ns in ['NI2007Case','I2047DirectChunks','Budget95Chunks','Root4055Main']:
    pattern = r'\nend '+ns+r'\n\s*namespace '+ns+r'\nopen Base\nopen Compute\nopen Search\n'
    merged = re.sub(pattern,'\n',merged)
mixed = (P/'not-budget-compute/MixedInputRoots.lean').read_text()
mixed_core,mixed_tail = compact.mixed_parts(mixed)
compact_chunks = []
compact_metrics = []
for name,body in chunks:
    stem = Path(name).stem
    if stem == 'BudgetInputNode':
        body = compact.thin_input_node(body)
    elif stem == 'BudgetRootObligations':
        body = compact.thin_root_node(body)
    elif stem == 'MixedInputRoots':
        body = mixed_tail
    body,metrics = compact.compact_numeric_modules(body)
    compact_metrics.append(dict(path=name,**metrics))
    compact_chunks.append((name,body))
    if stem == 'BudgetInputDefs':
        compact_chunks.append(('SharedMixedCore',mixed_core))
compact_rendered = [(name,ni.rendered_module(body)) for name,body in compact_chunks]
shared_only = prefix+'\n'.join(compact.short_names(body,A.TARGET) for _,body in compact_rendered)+suffix
fully_compact = compact.merge_chunk_scopes(shared_only,['NI2007Case','I2047DirectChunks','Budget95Chunks','Root4055Main'])
variants = {'FullProposedRaw':raw,'FullProposedShortNames':short,'FullProposedMergedChunks':merged,
            'FullProposedSharedAndInlined':fully_compact}
core_end = next(i for i,(name,_) in enumerate(compact_rendered)
                if Path(name).stem == 'RootSmallCertificates')
core = prefix+'\n'.join(compact.short_names(body,A.TARGET)
                       for _,body in compact_rendered[:core_end])+suffix
variants['SharedCompactCore124910'] = core
if args.official_final:
    final = (f'\ntheorem {A.MAIN} : {template} :=\n'
             f'  {A.TARGET}.exact14_of_projection_certificates\n'
             f'    {A.TARGET}.RootProjection.projection_certificates_checked\n')
    variants['FinalCompact124910'] = fully_compact+final
for name,body in variants.items():
    (OUT/(name+'.lean')).write_text(body)
compliance = {}
for name in ['SharedCompactCore124910','FullProposedSharedAndInlined']+(['FinalCompact124910'] if args.official_final else []):
    check = A.compliance(variants[name],row['imports'],name == 'FinalCompact124910')
    plain = subprocess.run(['python',str(ni.WORKSPACE/'pequalnp-proofs/tools/outside-read.py'),
                            '--all',str(OUT/(name+'.lean'))],capture_output=True,text=True)
    check['official_plain_read'] = {'exit_code':plain.returncode,'output':plain.stdout+plain.stderr}
    check['static_checks_pass'] = check['static_checks_pass'] and plain.returncode == 0
    compliance[name] = check
report = {
    'status':'static source assembly only; no kernel claim',
    'roots':roots,'extra_modules_in_dependency_order':[str(p) for p in ordered],
    'legacy_pruning':legacy,
    'components':[{'path':name,'bytes':len(body.encode()),'sha256':hashlib.sha256(body.encode()).hexdigest()} for name,body in rendered],
    'compact_components':[{'path':name,'bytes':len(body.encode())} for name,body in compact_rendered],
    'numeric_compaction':compact_metrics,
    'static_compliance':compliance,
    'variants':{name:{'bytes':len(body.encode()),'headroom':524288-len(body.encode()),'sha256':hashlib.sha256(body.encode()).hexdigest()} for name,body in variants.items()},
    'remaining_not_included':[] if args.official_final else ['official final exact14 theorem wrapper (approximately 1000 bytes)'],
}
(OUT/'source-size-report.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({'modules':len(ordered),'variants':report['variants'],'remaining':report['remaining_not_included']},indent=2))
