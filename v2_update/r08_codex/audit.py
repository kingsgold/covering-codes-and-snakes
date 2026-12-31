"""Cold replay from explicit certificates. No search code or saved tables imported."""
import sys,os,subprocess as sp,json,math,re,itertools,tempfile
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
import numpy as np
from qa4 import review
if not __debug__:raise RuntimeError('assertions required')
ROOT=Path(__file__).resolve().parent
os.chdir(ROOT)
out=Path('lead_audit/audit_r08_codex.json')
root_verify=Path('../verify.py').resolve()
cases={'partial2':(Path('records'),248),'triple':(Path('records'),247),'sat':(Path('records/sat'),247)}
def yaml_case(d,size):
    path=d/f'covering-code-5-9-4-upper-{size}.yml'
    lines=path.read_text().splitlines()
    assert lines[:7]==['constant: covering-code-5-9-4','bound: upper',f'value: {size}','kind: witness','witness:','  format: codewords','  data: |']
    assert len(lines)==size+9 and lines[-2:]==["date: '2026-12-29'",f'notes: Explicit radius-4 covering over 5 symbols, {size} distinct words.']
    assert all(re.fullmatch('    [0-4]{9}',x) for x in lines[7:-2])
    W=[x[4:] for x in lines[7:-2]]
    assert len(set(W))==size and W==sorted(W)
    assert json.loads(path.with_suffix('.json').read_text())==witness(W)
    return W
def witness(W):return dict(type='covering',q=5,n=9,R=4,seeds=W)
def transform(W):
    # Separability of Hamming distance, min over each 5-symbol fibre.
    D=np.full((5,)*9,10,dtype=np.uint8)
    a=np.array([list(map(int,s)) for s in W],dtype=int)
    D[tuple(a.T)]=0
    for axis in range(8,-1,-1):
        np.minimum(D,1+D.min(axis=axis,keepdims=True),out=D)
    return D
def word(a):return ''.join(map(str,a))
def dist(x,y):return sum(u!=v for u,v in zip(x,y,strict=True))
def holes(D):return [word(a) for a in np.argwhere(D>4)]
def run(cmd,expected=0,data=None,timeout=98):
    p=sp.run(cmd,input=data,capture_output=True,text=True,timeout=timeout)
    if p.returncode!=expected:
        raise RuntimeError((str(cmd[0]),p.returncode,p.stderr[-450:],p.stdout[-110:]))
    return p
def compile_one(pair):
    folder,name=pair
    run(['g++','-std=c++17','-O3','-Wall','-Wextra','-Werror',name+'.cpp','-o',folder/name])
def replay(folder,key,W,ok):
    assert len(W)==len(set(W)) and all(re.fullmatch('[0-4]{9}',x) for x in W)
    file=folder/(key+'.json')
    file.write_text(json.dumps(witness(W)))
    P=run([sys.executable,'-B',root_verify,file],0 if ok else 1)
    D=transform(W)
    missing=holes(D)
    hist=np.bincount(np.minimum(D.ravel(),5),minlength=6).tolist()
    B=json.loads(run([folder/'balls'],0 if ok else 2,
                 '5 9 4 '+str(len(W))+'\n'+'\n'.join(W)+'\n').stdout)
    assert B['size']==hist[0]==len(W) and B['space']==sum(hist)==5**9
    assert B['hits']==len(W)*sum(math.comb(9,j)*4**j for j in range(5))
    assert B['shells_and_misses']==hist and B['first_hole']==(missing[0] if missing else None)
    if ok:
        result=json.loads(P.stdout)
        assert result==dict(status='EXACT_COVER_PASS',mode='explicit',q=5,n=9,R=4,size=len(W),words_covered=5**9)
        assert D.max()==4 and not missing and B['private_min']>0
        return dict(passed=True,verify=result,cpp=B,numpy_matches=True)
    match=re.search(r"ValueError: Uncovered word '([0-4]{9})' \(covered (\d+)/1953125\)",P.stderr)
    assert match and match[1] in missing and int(match[2])==5**9-len(missing)
    assert all(min(dist(u,c) for c in W)>4 for u in {missing[0],match[1]})
    return dict(rejected_by_all=True,missing=len(missing),cpp_first=missing[0],python_first=match[1],numpy_matches=True)
def case(folder,key,W,prefix):
    result=replay(folder,key,W,True)
    # Remove an actual patch word. For two cases preserve size by changing
    # just one coordinate. A private point must become uncovered.
    for x in sorted(set(W)-set(prefix)):
        rest=[s for s in W if s!=x]
        m=holes(transform(rest))
        if key=='partial2' and m:
            bad=rest;change=dict(deleted=x);break
        y=next((a for a in m if dist(a,x)==4),None)
        if y is None:continue
        j=next(i for i in range(9) if x[i]==y[i])
        z=x[:j]+str((int(x[j])+1)%5)+x[j+1:]
        assert z not in W and dist(y,z)==5
        bad=sorted(rest+[z]);change=dict(before=x,after=z);break
    else:raise ValueError('no destructive example')
    neg=replay(folder,key+'-bad',bad,False)
    return result,{**change,**neg}
def weighted(folder,prefix):
    data=Path('records/fixed240.tsv').read_text().splitlines()
    pairs=[line.split() for line in data]
    assert len(pairs)==40 and all(re.fullmatch('[0-4]{9}',x) and y in ('1','2') for x,y in pairs)
    assert holes(transform(prefix))==[x for x,y in pairs]
    def call(rows,rc):
        stdin='\n'.join(prefix+[' '.join(p) for p in rows])+'\n'
        return run([folder/'weighted'],rc,stdin)
    obj=json.loads(call(pairs,0).stdout)
    # Second weighted check via Cartesian-product subsets of changed coordinates.
    score=np.zeros((5,)*9,dtype=np.uint8)
    for x,y in pairs:
        v=list(map(int,x))
        for t in range(5):
            for sub in itertools.combinations(range(9),t):
                ix=[([z for z in range(5) if z!=a] if i in sub else [a]) for i,a in enumerate(v)]
                score[np.ix_(*ix)]+=int(y)
    assert obj['distribution']==np.bincount(score.ravel()).tolist()
    assert obj['weight']==50 and obj['cap']==score.max()==8 and obj['unweighted']==7
    assert sum(obj['distribution'])==5**9 and int(score.sum())==50*38245
    assert 6*obj['cap']<obj['weight']
    # Same mass but a deliberately invalid placement of the double weights.
    c=word(np.unravel_index(int(score.argmax()),score.shape))
    byhit=sorted(pairs,key=lambda p:dist(c,p[0]))
    changed=[[a,str(1+int(i<10))] for i,(a,_) in enumerate(byhit)]
    broken=json.loads(call(changed,2).stdout)
    assert broken['weight']==50 and broken['cap']>8
    return {**obj,'corrupted_cap':broken['cap'],'negative_rejected':True,'numpy_matches':True,'fixed_minimum':247}
def baseline():
    assert 'SELF_TEST_PASS' in run([sys.executable,'-B',root_verify,'--self-test']).stdout
    return True
def audit(folder):
    # Byte comparison before/after cold replay avoids dependence on mutable
    # checksums, and no digests are exported.
    protected=[root_verify,Path('proof.sh'),Path('FixedPrefix.lean'),Path('qa4.py'),Path('audit.py'),
               Path('frontier/quaternary1/r07_pi/frames4.txt'),Path('logs/prefix240.txt'),
               Path('logs/partial2.raw'),Path('logs/quaternary1.raw'),Path('logs/sat-tail.json'),
               *Path('records').rglob('*.json'),*Path('records').rglob('*.yml'),Path('records/fixed240.tsv'),
               *[Path(n+'.cpp') for n in ('balls','parent','weighted')]]
    copies={p:p.read_bytes() for p in protected}
    assert baseline()
    w={key:yaml_case(*vals) for key,vals in cases.items()}
    prefix=Path('logs/prefix240.txt').read_text().split()
    assert len(prefix)==len(set(prefix))==240 and all(re.fullmatch('[0-4]{9}',s) for s in prefix)
    assert set(prefix)<set(w['triple']) and set(prefix)<set(w['sat'])
    assert set(w['triple'])!=set(w['sat'])
    assert set(w['sat'])-set(prefix)==set(json.loads(Path('logs/sat-tail.json').read_text()))
    log=Path('logs/partial2.raw').read_text().splitlines()
    wl,=[json.loads(s[8:]) for s in log if s.startswith('WITNESS ')]
    assert log[-1]=='RUN_COMPLETE' and sorted(wl['seeds'])==w['partial2'] and wl['size']==248
    jobs=('balls','parent','weighted')
    with ThreadPoolExecutor(3) as pool:
        list(pool.map(compile_one,[(folder,n) for n in jobs]))
        futures={key:pool.submit(case,folder,key,W,prefix) for key,W in w.items()}
        pos,neg={},{}
        for k,v in futures.items():pos[k],neg[k]=v.result()
        q4=pool.submit(review,folder/'parent')
        dual=pool.submit(weighted,folder,prefix)
        lean=run(['bash','proof.sh']).stdout.strip()
        assert 'FixedPrefix.seven' in lean and 'sorryAx' not in lean and 'warning:' not in lean
        assert not set(re.findall(r'\b[\w.]+\b',lean.split('[')[-1]))-{'propext','Quot.sound','Classical.choice'}
        four=q4.result();five=dual.result()
    assert all(p.read_bytes()==data for p,data in copies.items())
    return dict(round='r08_codex',scope='local frozen baselines; explicit constructions; fixed prefix only for minimality',
                all_passed=True,auto_submit=False,baseline_self_test=True,inputs_unchanged=True,
                checked_files=len(copies),positive=pos,negative=neg,
                weighted_obstruction=five,conditional_lean=lean,quaternary=four)
if __name__=='__main__':
    out.parent.mkdir(exist_ok=True)
    out.write_text(json.dumps(dict(all_passed=False,status='replay pending'))+'\n')
    with tempfile.TemporaryDirectory(dir=Path('scratch').resolve()) as d:
        report=audit(Path(d))
    out.write_text(json.dumps(report,indent=2)+'\n')
    print('all_passed',report['all_passed'],'positive',len(report['positive']),'negative',len(report['negative']),'+ 2 structural')
