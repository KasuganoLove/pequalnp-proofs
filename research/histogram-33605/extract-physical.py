"""Extract the dependencies of the physical bad-leaf proof from registered L-meta-33641."""
import argparse
import hashlib
from pathlib import Path

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('registered_source', type=Path)
parser.add_argument('output', type=Path)
args = parser.parse_args()
source = args.registered_source.read_bytes()
if hashlib.sha256(source).hexdigest() != 'c3c716d88da185c4b056d8dd0945dab2658b7ec5f09c4367e5d961e5f0836f78':
    raise SystemExit('Unexpected L-meta-33641 source')
text = source.decode('utf-8')
start_machine = text.index('\nnamespace PT\n')
start_circuits = text.index('\nnamespace Circ\n')
end_score = text.index('\nabbrev PF (hard : List (Obs k c))', text.index('\nlemma tracks_score (hk : 2 ≤ k)'))
extracted = text[:start_machine] + text[start_circuits:end_score] + '\nend S\nend PEqualNP.Outside.L_meta_33641\n'
if hashlib.sha256(extracted.encode()).hexdigest() != 'b91c267d997b17610b987700964cfc689e504d0d9f56319a803fab04cf4927ac':
    raise SystemExit('Extracted module differs from the verified object source')
args.output.parent.mkdir(parents=True, exist_ok=True)
args.output.write_text(extracted,encoding='utf-8')
