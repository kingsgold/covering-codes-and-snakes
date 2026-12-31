from pathlib import Path
import json
def shift(w,a,b):
    return ''.join(str((int(x)+a*int(y)+b*int(z))%5) for x,y,z in zip(w,'322032210','434421401'))
def generate():
    prefix=Path('logs/prefix240.txt').read_text().split()
    d=json.loads(Path('logs/dual.json').read_text())
    # Normalise the two suffix coordinates of the orbit representatives.
    # Recover U from the 225 prefix by scanning representatives only.
    from itertools import product
    import numpy as np
    universe=np.array(list(product(range(5),repeat=7)),dtype='i2')
    hit=np.zeros(len(universe),bool)
    for s in prefix[:225]:
        r=4-int(s[7]!='0')-int(s[8]!='0')
        hit|=(universe!=list(map(int,s[:7]))).sum(1)<=r
    U=[''.join(map(str,a))+'00' for a in universe[~hit]]
    assert len(U)==8
    result=[]
    for j,w in zip(d['lines'],d['weights']):
        x=shift(U[j//5],j%5,0)
        print(x,w)
        result.extend([(shift(x,0,k),w) for k in range(5)])
    assert len(result)==40 and sum(w for _,w in result)==50
    Path('records/fixed240.tsv').write_text(''.join(f'{x}\t{w}\n' for x,w in sorted(result)))
if __name__=='__main__':generate()
