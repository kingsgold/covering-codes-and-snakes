"""Integer dual search on 8 parallel lines. Only a proposed lower bound.
A separate cold pass will check the scores of all 5^9 centres directly."""
import numpy as np
import itertools,json
from pathlib import Path
m=19395706948
s=[j for j in range(40) if m>>j&1]
t=np.fromfile('scratch/inc0',dtype='u1').reshape(-1,40)
d=np.array([j.bit_count() for j in range(32)],dtype='i4')
inc=np.vstack([d[t[:,[j-j%5+(j%5-a)%5 for j in s]]] for a in range(5)])
inc=np.unique(inc,axis=0)
hi=inc.sum(1).max()
print('profiles',len(inc),'peak',hi,'top',inc[inc.sum(1)==hi][:8].tolist())
for x in range(1,10):
    for y in range(0,8):
        for sub in itertools.combinations(range(8),y):
            w=np.full(8,x)
            w[list(sub)]+=1
            cap=int((inc@w).max())
            if cap*6<5*sum(w):
                print('dual',w.tolist(),'sum',5*sum(w),'cap',cap)
                Path('logs/dual.json').write_text(json.dumps(dict(lines=s,weights=w.tolist(),cap=cap))+'\n')
                exit()
print('no two-level dual')
