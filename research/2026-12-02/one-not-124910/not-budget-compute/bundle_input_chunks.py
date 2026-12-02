#!/usr/bin/env python3
"""Bundle a complete input-chunk plan in its verified dependency order.

This only assembles source.  The resulting module still needs Lean checking.
Extra modules supplied with --before/--after retain their given order.
"""
import argparse
import hashlib
import json
from pathlib import Path
import re


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('manifest', type=Path)
    ap.add_argument('--before', type=Path, action='append', default=[])
    ap.add_argument('--after', type=Path, action='append', default=[])
    ap.add_argument('--output', type=Path, required=True)
    args = ap.parse_args()
    manifest = args.manifest.resolve()
    plan = json.loads(manifest.read_text())
    if not plan['plan_complete']:
        ap.error('the chunk plan must be complete before bundling')
    paths = [p.resolve() for p in args.before]
    paths += [Path(item['path']).resolve() for item in plan['modules_in_build_order']]
    paths += [p.resolve() for p in args.after]
    modules = [p.stem for p in paths]
    if len(modules) != len(set(modules)):
        ap.error('duplicate module names in bundle')
    local = set(modules)
    seen = set()
    imports = []
    bodies = []
    sources = []
    for p in paths:
        source = p.read_text()
        for name in re.findall(r'^import\s+(\S+)\s*$', source, re.M):
            if name in local:
                if name not in seen:
                    ap.error(f'{p.name} imports {name} before its definition')
            elif name not in imports:
                imports.append(name)
        bodies.append('-- Source: ' + p.name + '\n' +
                      re.sub(r'^import[^\n]*\n', '', source, flags=re.M))
        sources.append(dict(path=str(p), sha256=hashlib.sha256(source.encode()).hexdigest(),
                            bytes=len(source.encode())))
        seen.add(p.stem)
    combined = ''.join('import '+name+'\n' for name in imports) + '\n' + '\n'.join(bodies)
    output = args.output.resolve()
    output.parent.mkdir(parents=True, exist_ok=True)
    output.write_text(combined)
    report = dict(status='generated_not_compiled', module=output.stem,
                  path=str(output), source_sha256=hashlib.sha256(combined.encode()).hexdigest(),
                  bytes=len(combined.encode()), imports=imports, sources=sources,
                  plan=str(manifest), plan_sha256=hashlib.sha256(manifest.read_bytes()).hexdigest(),
                  scope=plan['scope'], selected_root_indices=plan.get('selected_root_indices'),
                  kernel_slices=len(plan['kernel_slices']),
                  notes=['This assembly does not certify the resulting Lean source.',
                         'Each numeric leaf retains its original bounded search obligation.'])
    receipt = output.with_suffix('.bundle.json')
    receipt.write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps({k:v for k,v in report.items() if k != 'sources'}))


if __name__ == '__main__':
    main()
