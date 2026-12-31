"""Find integral line weights by constrained minimax optimization.
All bounds are rechecked using integer arithmetic outside this search."""
import ctypes as ct
import json, itertools
from pathlib import Path
import numpy as np
import highspy as hs

lib=ct.CDLL('./bin/prices.so')
lib.init.restype=None
lib.init()
lib.top.argtypes=[ct.c_void_p,ct.c_int,ct.c_double,ct.c_void_p,ct.POINTER(ct.c_double)]
lib.top.restype=ct.c_int
data=Path('scratch/lines.txt').read_text().splitlines()
reps=data[0].split()
lines=[r.split()[:5] for r in data[1:]]
A=np.array([r.split()[5:] for r in data[1:]],dtype=int).T
assert len(lines)==200 and len(reps)==6 and A.sum(0).min()>=1
owner=A.astype(bool).sum(0)
priv=(owner==1)&(A.sum(0)==1)
print(reps, 'single slots', A[:,priv].sum(1),flush=True)
def separate(p,cap=0,k=100):
    tmp=np.ascontiguousarray(p,dtype=np.float64)
    pool=np.empty((k,200),np.int32)
    assert tmp.shape==(200,)
    high=ct.c_double()
    n=lib.top(tmp.ctypes.data,k,cap,pool.ctypes.data,ct.byref(high))
    return high.value,pool[:n]
def record(x,dropped):
    x=x.astype(np.int64)
    assert x.max()<10**6 and x.min()>=0
    peak=int(separate(x,k=1)[0])
    if (5*len(dropped)-1)*peak>=5*int(x.sum()):return None
    return dict(drop=list(dropped),cap=peak,total=5*int(x.sum()),
                lines={lines[i][0]:int(x[i]) for i in np.flatnonzero(x)})
