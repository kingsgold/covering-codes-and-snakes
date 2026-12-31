"""Keep the weights near the uniform prices on each orbit's private lines.
Separate infeasible rows against the full quotient. An LP failure here
simply means that no certificate was produced by this procedure."""
import sys,itertools,json
from pathlib import Path
from prices_lib import A,priv,hs,np,separate,record,lines,reps

def work(drop):
    mean=A*np.where(priv,1.,0.)
    mean/=mean.sum(1)[:,None]
    z=mean[list(drop)].sum(0)
    active=np.flatnonzero(A[[i for i in range(6) if i not in drop]].sum(0)==0)
    k=len(drop)
    m=hs.Highs();m.silent();m.setOptionValue('threads',1)
    w=m.addVariables(len(active),lb=0.,ub=1.)
    # Minimize L1 change, keeping total mass fixed and the price ceiling
    # strictly below the bound that would allow one fewer replacement.
    diff=m.addVariables(len(active),lb=0.,ub=1.,obj=1.)
    for i,j in enumerate(active):
        m.addConstr(w[i]-z[j]<=diff[i])
        m.addConstr(z[j]-w[i]<=diff[i])
    m.addConstr(sum(w[i] for i in range(len(active)))==k)
    bound=(5*k)/(5*k-1)-0.0001
    for iteration in range(30):
        peak,rows=separate(z,bound+1e-7,64)
        if peak<bound+1e-6:
            for scale in (100000,1000000):
                r=record(np.rint(z*scale),drop)
                if r:return r
            return None
        for row in rows:
            m.addConstr(sum(int(row[j])*w[i] for i,j in enumerate(active) if row[j])<=bound)
        m.run()
        if m.getModelStatus()!=hs.HighsModelStatus.kOptimal:return None
        z=np.zeros(200);z[active]=m.vals(w)
    return None

ans=[]
tag=sys.argv[1]
for d in map(int,sys.argv[2:]):
    for x in itertools.combinations(range(6),d):
        certificate=work(x)
        if certificate:ans.append(certificate)
        print(x,certificate and (certificate['total'],certificate['cap']),flush=True)
        Path('scratch/weights-'+tag+'.json').write_text(json.dumps(dict(reps=reps,cases=ans))+'\n')
