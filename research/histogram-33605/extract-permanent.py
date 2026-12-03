"""Extract the matching-count lemma from the registered 32063 source for local replay."""
import argparse
import hashlib
from pathlib import Path

EXPECTED = '2ddad0779730e751430d988ea8ec37b20875256c4803274a5a9f7483b4924927'


def prepare(source: Path, output: Path) -> None:
    raw = source.read_bytes()
    if hashlib.sha256(raw).hexdigest() != EXPECTED:
        raise ValueError('Expected the registered content of L_meta_32063.lean')
    text = raw.decode()

    def section(start: str, end: str) -> str:
        left = text.index(start)
        return text[left:text.index(end, left + 1)]

    result = ''.join([
        'import Mathlib\nnamespace PEqualNP.Outside.L_meta_32063.L924\n',
        section('def verts (', 'def lift (L : ℕ)'),
        section('def Pset (', 'theorem partner_invol {'),
        'end PEqualNP.Outside.L_meta_32063.L924\nnamespace PEqualNP.Outside.L_meta_32063.Bridge\n',
        section('def edgeSet {n', 'theorem mem_base_iff_mem_lift'),
        section('theorem m_n_eq_permanent (', 'theorem Z_mod_b_eq_permanent ('),
        'end PEqualNP.Outside.L_meta_32063.Bridge\n',
    ])
    output.write_text(result)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('source', type=Path)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    prepare(args.source, args.output)
