"""Fresh SAT synthesis from the fixed 240-centre prefix, without founder tail.
Generate candidate incidence by scanning Hamming balls around residual words.
The encoding includes all masks meeting the specified hit threshold.
"""
import sys,json
from pathlib import Path
from itertools import combinations,product
import numpy as np
from pysat.solvers import Solver
from pysat.card import CardEnc,EncType
from emit import emit
def nums(arr):return np.asarray([list(map(int,w)) for w in arr],dtype=np.int32)
def words(xs):return [''.join(str(x//5**j%5) for j in range(9)) for x in xs]
def missing(prefix):
    d=np.full((5,)*9,10,dtype=np.uint8)
    d[tuple(nums(prefix).T)]=0
    for j in range(9):np.minimum(d,d.min(axis=j,keepdims=True)+1,out=d)
    return np.argwhere(d>4)
def candidates(U,threshold):
    # Each point contributes its bit to precisely its radius-4 neighbours.
    unit=np.eye(9,dtype=np.int32)
    err=[np.zeros((1,9),dtype=np.int32)]
    for i in range(1,5):
        v=np.array(list(product(range(1,5),repeat=i)),dtype=np.int32)
        err.extend(v@unit[list(sub)] for sub in combinations(range(9),i))
    E=np.vstack(err)
    assert len(E)==38245 and len(U)<=63
    masks=np.zeros(5**9,dtype=np.uint64)
    for i,w in enumerate(U):
        offsets=((E+w)%5)@(5**np.arange(9))
        masks[offsets]|=np.uint64(1<<i)
    values,ind=np.unique(masks,return_index=True)
    return {int(x):int(j) for x,j in zip(values,ind) if int(x).bit_count()>=threshold}
def sat(prefix,limit,threshold):
    U=missing(prefix)
    print('prefix',len(prefix),'holes',len(U),flush=True)
    options=candidates(U,threshold)
    rows=[[i for i,x in enumerate(options,1) if x>>j&1] for j in range(len(U))]
    assert all(rows)
    card=CardEnc.atmost(list(range(1,len(options)+1)),bound=limit,encoding=EncType.seqcounter)
    print('masks',len(options),'capacity',max(x.bit_count() for x in options),'vars',card.nv,'clauses',len(card.clauses)+len(rows),flush=True)
    with Solver(name='cadical195',bootstrap_with=rows+card.clauses) as s:
        s.conf_budget(100000)
        ok=s.solve_limited()
        print('SAT status',ok,s.accum_stats(),flush=True)
        if not ok:return
        mdl=set(s.get_model())
    extra=words([x for i,x in enumerate(options.values(),1) if i in mdl])
    assert len(extra)<=limit and not len(missing(prefix+extra))
    print('models extra',*extra)
    Path('logs/sat-tail.json').write_text(json.dumps(extra)+'\n')
    emit(prefix+extra,9,4,"records/sat")
if __name__=='__main__':
    # The solver has no access to previously found free centres.
    prefix=Path('logs/prefix240.txt').read_text().split()
    assert len(prefix)==len(set(prefix))==240
    sat(prefix,7,5)
