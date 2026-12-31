from pathlib import Path
import json
def emit(words,n,r,where='records'):
    assert len(words)==len(set(words)) and all(len(w)==n and set(w)<=set('01234') for w in words)
    name=f'covering-code-5-{n}-{r}'
    Path(where).mkdir(exist_ok=True,parents=True)
    out=Path(where)/f'{name}-upper-{len(words)}.yml'
    text=f"""constant: {name}
bound: upper
value: {len(words)}
kind: witness
witness:
  format: codewords
  data: |
"""
    text+=''.join(f'    {s}\n' for s in sorted(words))
    text+=f"date: '2026-12-29'\nnotes: Explicit radius-{r} covering over 5 symbols, {len(words)} distinct words.\n"
    out.write_text(text)
    out.with_suffix('.json').write_text(json.dumps(dict(type='covering',n=n,q=5,R=r,seeds=sorted(words)),indent=2)+'\n')
    print(out)
if __name__=='__main__':
    x,=[json.loads(a[8:]) for a in Path('logs/partial2.raw').read_text().splitlines() if a.startswith('WITNESS ')]
    assert len(x['seeds'])==248 and x['tag']=='q5d'
    emit(x['seeds'],9,4)
