"""Private CPU: a 200-point quotient via residual projection and weight-guided repair."""
from pathlib import Path
import numpy as np, subprocess as sp, time
from mixed import facts,emit,digits,log,normal_rows
start=time.monotonic()

def solve(tag,seconds):
    G,S,R,T,V,I,J=facts(tag);k,n=G.shape
    assert len(V)==8 and k in (2,3)
    perm=I.argsort();I=I[perm];J=J[perm]
    sep=np.r_[0,np.flatnonzero(I[:-1]!=I[1:])+1,len(I)]
    # Quotient by <h> (not by ker h), so the surviving two coordinates
    # implement the same 25 translations for both input lengths.
    if k==2:
        directions=[None];target=23;lower=17
    else:
        directions=list(normal_rows(T));target=7;lower=5
        np.random.default_rng(90612).shuffle(directions)
    t0=time.monotonic()
    for it,h in enumerate(directions):
        if h is not None:
            pivot=np.flatnonzero(h)[0];keep=[i for i in range(k) if i!=pivot]
            ids=((T-T[:,pivot,None]*h)%5)[:,keep]@np.array([1,5])
            sub=(h@G%5)[None,:]
        else:
            keep=[0,1];ids=np.arange(25);sub=np.empty((0,n),dtype=int)
        reps=digits(np.arange(25),2)@G[keep]%5
        proj=25*(J//len(T))+ids[J%len(T)]
        raw=[];counts=[]
        for a,b in zip(sep[:-1],sep[1:]):
            if b-a<7:continue
            p=np.unique(proj[a:b]);counts.append(len(p))
            if len(p)<(7 if k==2 else 34):continue
            raw.append((int(I[a]),p))
        if not raw:continue
        all_count=len(raw)
        # Keep all ties near the top in a bounded per-translation catalogue.
        if len(raw)>7000:
            raw.sort(key=lambda z:-len(z[1]));raw=raw[:7000]
        data=str(len(raw))+'\n'+'\n'.join(f'{x} {len(a)} '+' '.join(map(str,a)) for x,a in raw)+'\n'
        remaining=seconds-(time.monotonic()-t0)
        if remaining<2:break
        budget=max(1,remaining/(len(directions)-it))
        log('CASE',tag,it,'peak',max(counts),'raw',all_count,'take',len(raw),'k',target,'h',h,'budget',round(budget,2))
        p=sp.run(['./residue',str(budget),str(target),str(lower),str(31715+it)],input=data,text=True,capture_output=True,timeout=budget+60)
        if p.stderr:print(p.stderr)
        p.check_returncode()
        for line in p.stdout.splitlines():
            log(tag,line)
            if not line.startswith('PATCH '):continue
            pairs=np.array(list(map(int,line.split()[1:]))).reshape(-1,2)
            x=(digits(pairs[:,0],n)+reps[pairs[:,1]])%5
            emit(tag,G,S,sub,reps,x,V,R)
            target=len(pairs)-1
        if target<lower:break
    log('end',tag,'seconds',round(time.monotonic()-t0,3))

if __name__=='__main__':
    sp.run(['g++','-std=c++17','-O3','-march=native','residue.cpp','-o','residue'],check=True,timeout=70)
    solve('q5d',800)
    solve('q5c',1900)
    print('RESIDUE_DONE',round(time.monotonic()-start,2))
