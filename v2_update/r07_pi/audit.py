"""Fresh Colab CPU VM: only YAML, transition text and verifiers; no search code."""
import json, subprocess, sys, time, itertools
from pathlib import Path
import numpy as np
import yaml

begin=time.monotonic()
sys.path.insert(0,str(Path('..').resolve()))
from verify import verify_artifact

def run(*args,rc=0):
    p=subprocess.run(args,capture_output=True,text=True,timeout=130)
    if p.returncode!=rc: raise RuntimeError((args,p.returncode,p.stdout[-250:],p.stderr[-250:]))
    return (p.stdout+p.stderr).strip()

def require(check,reason):
    if not check: raise ValueError(reason)

def pairwise(n,ts,cycle):
    # Path distances via parity of the substring between each pair of vertices.
    # Compute parity signatures by Boolean prefix sums, not neighbour lookups.
    a=np.array([int(c,36) for c in ts]); require(len(a)>0 and max(a)<n,'coordinate')
    v=np.empty((len(ts)+1,n),dtype=np.uint8); v[0]=0
    v[1:]=np.cumsum(a[:,None]==np.arange(n),axis=0)%2
    if cycle:
        require(len(ts)>=4 and not v[-1].any(),'closure')
        v=v[:-1]
    # For each nonconsecutive pair d_H must exceed 1.
    w=np.packbits(v,axis=1,bitorder='little')
    lut=np.array([x.bit_count() for x in range(256)],dtype=np.uint8)
    lowest=n
    for j in range(0,len(w),80):
        b=w[j:j+80]
        d=lut[b[:,None,:]^w[None,:,:]].sum(axis=2,dtype=np.uint8)
        k=np.arange(j,j+len(b))
        require((d[np.arange(len(b)),k]==0).all(),'self')
        gap=np.abs(k[:,None]-np.arange(len(w)))
        adj=gap==1
        if cycle:adj|=(gap==len(w)-1)
        require((d[adj]==1).all(),'edge')
        far=(k[:,None]<np.arange(len(w)))&~adj
        if far.any():lowest=min(lowest,int(d[far].min()))
        require(lowest>=2,'non-edge')
    return {'pairs':len(w)*(len(w)-1)//2,'min_nonedge_distance':lowest}

def transform(q,n,R,gens,seeds):
    # No syndrome arithmetic. Expand the full code and apply n separable
    # min-plus transforms (one coordinate allows substitution at cost one).
    full=set()
    for c in itertools.product(range(q),repeat=len(gens)):
        shift=[sum(int(g[i])*j for g,j in zip(gens,c)) for i in range(n)]
        for s in seeds:
            require(len(s)==n and set(s)<=set('0123456789'[:q]),'bad word')
            w=tuple((int(ch)+a)%q for ch,a in zip(s,shift))
            require(w not in full,'duplicate expanded word');full.add(w)
    # A single seed with no generator cannot cover if R<n. Still do the
    # transform on the negative cases, independently of the volume estimate.
    d=np.full((q,)*n,n+1,dtype='u1')
    for w in full:d[w]=0
    for i in range(n):np.minimum(d,d.min(axis=i,keepdims=True)+1,out=d)
    radius=int(d.max());require(radius<=R,'uncovered in full space')
    hist=[int(np.count_nonzero(d==i)) for i in range(radius+1)]
    require(sum(hist)==q**n and hist[0]==len(full),'distance distribution')
    return dict(radius=radius,full_words=q**n,distance_histogram=hist)

def evaluate(kind,n,data,valid,slot):
    result={}
    try:
        a=verify_artifact(data)
    except ValueError as e:
        if valid:raise
        require('exceeds MAX_SYNDROMES' not in str(e),'resource limit is not mathematical rejection')
        result['verify.py']=str(e)
    else:
        require(valid,'verify.py accepted negative')
        result['verify.py']=a
    tmp=Path(slot)
    if kind in ('coil','snake'):
        tr=data['transitions'];tmp.write_text(tr+'\n')
        out=run('./check',kind,str(n),str(tmp),rc=0 if valid else 1)
        if valid: require(f'len={len(tr)} ' in out,'length mismatch')
        else: require('FAIL' in out,'C++ negative')
        third=lambda:pairwise(n,tr,kind=='coil')
    else:
        S=data['seeds']; G=[''.join(map(str,g)) for g in data.get('generator',[])]
        q,R=data['q'],data['R']
        tmp.write_text('\n'.join([f'{q} {n} {R} {len(G)} {len(S)}',*G,*S])+'\n')
        out=run('./check','covering',str(tmp),rc=0 if valid else 1)
        if valid:require(f'dup=0 size={len(S)*q**len(G)} ' in out,'size mismatch')
        else:require('CPP_FAIL covering' in out,'C++ negative')
        npout=run(sys.executable,'-B','../tools/triple_verify_cov.py',str(tmp),rc=0 if valid else 1)
        require(('NP_ROLL_PASS' if valid else 'uncov=') in npout,'unexpected np.roll result')
        result['np.roll']=npout.splitlines()[-1]
        third=lambda:transform(q,n,R,G,S)
    result['verify_cpp']=out
    label='full_min_plus' if kind=='covering' else 'pairwise'
    try:a=third()
    except ValueError as e:
        if valid: raise
        result[label]=str(e)
    else:
        require(valid,'independent verifier accepted negative');result[label]=a
    return result

def main():
    require(__debug__,'assertions disabled')
    result=dict(round='r07_pi',auto_submit=False,scope='witness validity only; not optimality or live novelty',positive=[],destructive_controls=[])
    import shutil, os
    print('VM tools:',{x:bool(shutil.which(x)) for x in ['lean','leanchecker','drat-trim']})
    if Path('PatchBarrier.lean').is_file() and shutil.which('lean') and shutil.which('leanchecker'):
        os.environ['LEAN_PATH']='.'
        version=run('lean','--version')
        if '4.36.0' in version:
            print('Lean Init',version,run('lean','-j','1','-o','PatchBarrier.olean','PatchBarrier.lean'))
            print('Kernel',run('leanchecker','-v','PatchBarrier'))
    run('g++','-std=c++17','-O3','../tools/verify_cpp.cpp','-o','check')
    result['self_test']=run(sys.executable,'-B','../verify.py','--self-test')
    require('SELF_TEST_PASS' in result['self_test'],'self test')
    for i,file in enumerate(sorted(Path('records').glob('*.yml'))):
        y=yaml.safe_load(file.read_text()); w=y['witness']; value=y['value']; key=y['constant']
        require(file.stem==f"{key}-{y['bound']}-{value}" and y['kind']=='witness','wrong metadata')
        neg=[]
        if key.startswith(('snake-in-the-box-','coil-in-the-box-')):
            n=int(key.split('-')[-1]); kind=key.split('-')[0]
            require(y['bound']=='lower' and w['format']=='transitions' and w['file']==file.with_suffix('.txt').name,'metadata')
            ts=''.join((file.parent/w['file']).read_text().split());require(value==len(ts),'length')
            data=dict(type=kind,n=n,transitions=ts)
            neg=[('duplicate vertex',dict(data,transitions='00'+ts)),('chord',dict(data,transitions='012102' if kind=='coil' else '010'))]
            if kind=='coil':neg.append(('broken closure',dict(data,transitions=ts[:-1])))
        else:
            q,n,R=map(int,key.split('-')[-3:]); kind='covering'
            require(y['bound']=='upper' and w['format']=='codewords','metadata')
            data=dict(type=kind,q=q,n=n,R=R,seeds=w['data'].split())
            G=w.get('linear',[])
            if G:data['generator']=[list(map(int,g)) for g in G]
            require(q**len(G)*len(data['seeds'])==value,'size')
            neg=[('truncate to one seed (same kernel)',dict(data,seeds=data['seeds'][:1]))]
        pos=evaluate(kind,n,data,True,'positive'+str(i))
        require(pos['verify.py'].get('length',pos['verify.py'].get('size'))==value,'declared value')
        result['positive'].append(dict(file=str(file),value=value,checks=pos))
        for reason,bad in neg:
            checks=evaluate(kind,n,bad,False,'negative'+str(i))
            result['destructive_controls'].append(dict(file=file.name,mutation=reason,rejected_by=checks))
        print('COLD',key,value,'elapsed',round(time.monotonic()-begin,2),flush=True)
    require(result['positive'] and len(result['destructive_controls'])>=3,'missing audit inputs')
    result['parity']=run(sys.executable,'-B','parity.py').splitlines()
    require('PARITY_DONE' in result['parity'],'parity regression')
    result['all_passed']=True
    print('AUDIT_JSON',json.dumps(result,separators=(',',':')),flush=True)
    print('AUDIT_DONE',round(time.monotonic()-begin,2),flush=True)

if __name__=='__main__':main()
