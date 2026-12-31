"""Expand the search identifiers without any binary incidence tables."""
from pathlib import Path
import json,sys
P=Path('records')
G=['1231211100','1110014010','0001111001']
def add(x,y,k=1):
    return ''.join(str((int(a)+k*int(b))%5) for a,b in zip(x,y,strict=True))
def word(i):
    u=''.join(str(i//5**j%5) for j in range(7))+'000'
    for j,row in enumerate(G):u=add(u,row,i//5**(7+j)%5)
    return u
def write(p,d):
    p.write_text(json.dumps(d,indent=2)+'\n')
def main():
    global P
    if len(sys.argv)>2: P=Path(sys.argv[2])
    P.mkdir(exist_ok=True,parents=True)
    lines=Path(sys.argv[1]).read_text().splitlines()
    line=next(x for x in lines if x.startswith('SOLVED '))
    prefix,suffix=line.split('+')
    _,core,h,*seeds=prefix.split()
    assert core=='1'
    step=word(int(h)*78125)
    base=[word(i*78125) for i in range(125)]
    orbs=list(map(word,map(int,seeds)))
    extra=list(map(word,map(int,suffix.split())))
    patch=[add(w,step,k) for w in orbs for k in range(5)]+extra
    code=sorted(base+patch)
    size=len(code)
    assert size==len(set(code))<158
    write(P/'parameters.json',dict(generators=G,step=step,representatives=orbs,free=extra))
    (P/'solution.txt').write_text(line+'\n')
    stem='covering-code-5-10-5-upper-'+str(size)
    write(P/(stem+'.json'),dict(type='covering',q=5,n=10,R=5,seeds=code))
    (P/(stem+'.yml')).write_text(f"""constant: covering-code-5-10-5
bound: upper
value: {size}
kind: witness
witness:
  format: codewords
  data: |
"""+''.join('    '+w+'\n' for w in code)+f"""date: '2026-12-29'
notes: Explicit radius-5 covering over 5 symbols, {size} distinct words.
""")
    print(stem,step,orbs,extra)
if __name__=='__main__':main()
