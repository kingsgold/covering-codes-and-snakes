import json,re
from pathlib import Path
for name in ('STATUS.md','experiments.md'):
    s=Path(name).read_text()
    for f in re.findall(r'\]\(([^)]+)\)',s):
        assert Path(f).is_file(),f
a=json.loads(Path('lead_audit/audit_r08_codex.json').read_text())
assert a['all_passed'] and not a['auto_submit'] and a['inputs_unchanged']
assert all(x['passed'] and x['verify']['words_covered']==5**9 for x in a['positive'].values())
assert all(x['rejected_by_all'] for x in a['negative'].values())
assert a['quaternary']['corrupt_pair_rejected'] and a['weighted_obstruction']['negative_rejected']
x,y=(a['positive'][k]['cpp']['shells_and_misses'] for k in ('triple','sat'))
assert x[0]==y[0]==247 and y[2]-x[2]==73 and sum(x)==sum(y)==5**9
rows=[list(map(int,l.split())) for i in range(6) for l in Path(f'logs/six{i}.log').read_text().splitlines()]
assert len(rows)==247 and [r[1] for r in rows if r[-1]>=30000000]==[78125727808]
assert Path('logs/final_six.log').read_text().split()==['8','78125727808','8','20270','51601664']
assert Path('logs/repair0.log').read_text().splitlines()[29].startswith('FOUND ')
print('DELIVERY PASS 247 x 2, 248 x 1, negatives 3+2, report links OK')
