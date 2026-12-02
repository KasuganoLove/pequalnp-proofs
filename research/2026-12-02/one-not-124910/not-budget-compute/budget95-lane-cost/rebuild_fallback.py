#!/usr/bin/env python3
"""Rebuild the isolated budget95 fallback from an immutable canonical source.

No Lean, network, shell, source search, or in-place update is performed.
Both source and result hashes are fixed by the adjacent edit specification.
"""
import argparse,hashlib,json
from pathlib import Path
p=argparse.ArgumentParser(description=__doc__)
p.add_argument('--base',type=Path,required=True)
p.add_argument('--output',type=Path,required=True)
p.add_argument('--spec',type=Path,default=Path(__file__).with_name('fallback-edit-spec.json'))
a=p.parse_args();assert a.base.resolve()!=a.output.resolve(),'refusing in-place source update'
spec=json.loads(a.spec.read_text());source=a.base.read_bytes()
assert len(source)==spec['base_bytes'] and hashlib.sha256(source).hexdigest()==spec['base_sha256'],'canonical base differs'
text=source.decode()
for i,edit in enumerate(spec['edits']):
    assert text.count(edit['old'])==edit['expected_count'],f'edit {i} occurrence mismatch'
    text=text.replace(edit['old'],edit['new'])
result=text.encode()
assert len(result)==spec['result_bytes'] and hashlib.sha256(result).hexdigest()==spec['result_sha256'],'result differs'
a.output.parent.mkdir(parents=True,exist_ok=True);a.output.write_bytes(result)
assert a.base.read_bytes()==source,'canonical source unexpectedly changed'
print(json.dumps(dict(status='source_rebuilt_NOT_Lean_checked',output=str(a.output),bytes=len(result),sha256=spec['result_sha256'])))
