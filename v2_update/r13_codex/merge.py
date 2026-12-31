"""Use the first integer certificate obtained for each removed subset."""
from pathlib import Path
import json
from itertools import combinations
base=Path('records/duals.json')
data=json.loads(base.read_text())
certs={tuple(r['drop']):r for r in data['cases']}
for p in sorted(Path('scratch').glob('weights-*.json')):
    d=json.loads(p.read_text());assert d['reps']==data['reps']
    for r in d['cases']:certs.setdefault(tuple(r['drop']),r)
assert all(k in certs for n in [1,2] for k in combinations(range(6),n))
data['cases']=[certs[k] for k in sorted(certs,key=lambda k:(len(k),k))]
print('cases',len(certs),'triples',sorted(k for k in certs if len(k)==3))
base.write_text(json.dumps(data,indent=2)+'\n')
