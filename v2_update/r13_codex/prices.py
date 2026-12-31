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
def dual(dropped):
    kept=[i for i in range(6) if i not in dropped]
    need=5*len(dropped)
    rest=A[kept].sum(0)==0
    act=np.flatnonzero(rest)
    normalized=A*np.where(priv,1.,0.)
    normalized/=normalized.sum(1)[:,None]
    z=normalized[list(dropped)].sum(0)
    def test(z):
        scales=[1,2,3,4,5,10,30,100,300,1000,10000]
        for k in scales:
            p=np.rint(z*k/z.max())
            if (need-1)*(A@p).max()>=5*p.sum():continue
            r=record(p,dropped)
            if r is not None:return r
        return None
    ans=test(z)
    if ans:return ans
    m=hs.Highs();m.silent();m.setOptionValue('threads',1)
    # bound weights away from highly concentrated LP vertices
    w=m.addVariables(len(act),lb=0.,ub=1.,obj=1.0)
    m.setMaximize()
    def constrain(row):
        m.addConstr(sum(int(row[i])*w[j] for j,i in enumerate(act) if row[i])<=1)
    for i in dropped:constrain(A[i])
    for step in range(32):
        m.run()
        if m.getModelStatus()!=hs.HighsModelStatus.kOptimal:break
        z=np.zeros(200);z[act]=m.vals(w)
        if 5*z.sum()<=need-1+1e-7:break
        high,rows=separate(z,1.00000001,200)
        if (need-1)*high+1e-6<5*z.sum():return test(z)
        if not len(rows):break
        for row in rows:constrain(row)
    print('undecided',dropped,'step',step,flush=True)
    return None
answers=[]
for k in ([int(i) for i in __import__("sys").argv[1:]] or [1,2,3]):
    for drop in itertools.combinations(range(6),k):
        r=dual(drop)
        if r:
            answers.append(r)
            print(drop,r['cap'],r['total'],len(r['lines']),flush=True)
    Path('records/duals.json').write_text(json.dumps(dict(reps=reps,cases=answers),indent=2)+'\n')
