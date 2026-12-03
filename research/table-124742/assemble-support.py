"""Recreate the two local Lean imports used by Support349.lean from registered source bytes."""
import argparse
import hashlib
from pathlib import Path

DONORS = [
    ('V_meta_124932__k14.lean',
     '48523f05f6435e16f91e2d6601658477cccb6abeb7284dbba9814b83fd45200b',
     'end PEqualNP.Outside.V_meta_124932__k14_aux.Restriction\n',
     '', 'RegisteredRestriction349'),
    ('V_meta_123678__k11.lean',
     '062d7eb7c4b7bfa7322b5f86be0daf9990844818b867bd1ccb34f9a9093a289a',
     'end MinorCert\n',
     'end PEqualNP.Outside.V_meta_123678__k11\n','Registered5805'),
]

def main():
    a=argparse.ArgumentParser(description=__doc__)
    a.add_argument('registered',type=Path,help='directory containing the two registered Lean files')
    a.add_argument('out',type=Path,help='local directory for generated modules')
    args=a.parse_args();args.out.mkdir(parents=True,exist_ok=True)
    for name,expected,split,ending,mod in DONORS:
        raw=(args.registered/name).read_bytes()
        if hashlib.sha256(raw).hexdigest()!=expected:
            raise ValueError('registered source hash mismatch: '+name)
        s=raw.decode()
        if s.count(split)!=1:raise ValueError('unexpected extraction boundary')
        (args.out/(mod+'.lean')).write_text(s[:s.index(split)]+split+ending)

if __name__=='__main__':main()
