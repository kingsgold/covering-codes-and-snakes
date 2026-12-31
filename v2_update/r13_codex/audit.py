"""Cold replay from the frozen code and integer certificates only."""
import itertools as it
import sys, os, re, json, subprocess as sp
from pathlib import Path
from tempfile import TemporaryDirectory
if not __debug__:raise RuntimeError('assertions required')
OLD=Path('../r12_codex/records')
OUT=Path('lead_audit/audit_r13_codex.json')
N=5**10
def run(cmd,stdin=None,rc=0,wd=None):
    p=sp.run(cmd,text=True,input=stdin,cwd=wd,stdout=sp.PIPE,stderr=sp.STDOUT,timeout=100)
    if p.returncode!=rc:
        print(cmd[0],p.returncode,p.stdout[:900],flush=True)
        raise RuntimeError('unexpected exit')
    return p.stdout
def build(folder):
    for name,src in [('cube','../r12_codex/verify_full.cpp'),('shell','../r10_codex/sphere.cpp'),
                     ('score','score.cpp'),('balls','balls.cpp')]:
        run(['g++','-O3','-std=c++20','-march=native',src,'-o',folder/name])
def checked(words):
    assert all(re.fullmatch('[0-4]{10}',x) for x in words)
    assert len(words)==len(set(words))
    return sorted(words)
def full(folder,words,ok):
    stdin='\n'.join(checked(words))+'\n'
    a,b=[json.loads(run([folder/t],stdin,0 if ok else 2)) for t in ['cube','shell']]
    assert len(words)==a['size']==b['size']
    holes=checked(a['holes'])
    assert len(holes)==sum(a['distances'][6:]) and (not holes)==ok
    assert a['distances'][:6]+[len(holes)]==b['shells_and_misses']
    assert b['first_miss']==(holes[0] if holes else None)
    assert sum(a['distances'])==N and b['incidence']==320249*len(words)
    assert a['distances'][0]==len(words)
    return dict(size=len(words),distances=a['distances'],missed=len(holes),
                first_miss=b['first_miss'],min_private=b['min_private']),holes
def mix(g,c):
    return ''.join(str(sum(int(d)*t for d,t in zip(col,c,strict=True))%5) for col in zip(*g,strict=True))
def d(x,y):
    return sum(a!=b for a,b in zip(x,y,strict=True))
def score(folder,table):
    ms=len(table)
    words=sorted(set().union(*(a.keys() for a in table)))
    inp=f'{len(words)} {ms}\n'+''.join(x+' '+' '.join(str(a.get(x,0)) for a in table)+'\n' for x in words)
    s,t=[run([folder/n],inp) for n in ['score','balls']]
    assert s==t
    rows=s.splitlines()
    assert int(rows[0])==N and len(rows)==ms+1
    return [list(map(int,e.split())) for e in rows[1:]]
def lean(folder,name,bad_from,bad_to,theorem):
    src=Path(name+'.lean').read_text()
    assert re.findall(r'^import (.+)',src,re.M)==['Init']
    assert not re.search(r'\b(unsafe|sorry|admit|axiom|native_decide|extern|implemented_by)\b',src)
    assert src.count(bad_from)==1
    os.environ['LEAN_PATH']=str(folder)
    (folder/(name+'.lean')).write_text(src)
    out=run(['lean','-j1','-o',name+'.olean',name+'.lean'],wd=folder)
    a=re.search(r"'"+name+r"\."+theorem+r"' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",out)
    assert a,out[:700]
    axioms=a[1].split(', ') if a[1] else []
    assert set(axioms)<={'propext','Classical.choice','Quot.sound'}
    log=run(['leanchecker','-v',name],wd=folder)
    assert 'replaying '+name in log
    Path('logs',name+'-kernel.log').write_text(out+log)
    (folder/'Broken.lean').write_text(src.replace(bad_from,bad_to))
    bad=run(['lean','-j1','Broken.lean'],rc=1,wd=folder)
    assert 'error' in bad and 'Broken.lean:' in bad
    Path('logs',name+'-negative.log').write_text(bad)
    return dict(theorem=name+'.'+theorem,axioms=axioms,kernel_exit=0,corruption_rejected=True)
def audit(folder):
    root=[sys.executable,'-B','../verify.py']
    assert 'SELF_TEST_PASS' in run(root+['--self-test'])
    assert 'version 4.36.0,' in run(['lean','--version'])
    build(folder)
    targets=json.loads(Path('records/duals.json').read_text())
    old=json.loads((OLD/'parameters.json').read_text())
    reps=targets['reps']
    assert len(reps)==6 and sorted(reps)==sorted(old['representatives'])
    step=old['step']
    assert step=='1232322101'
    G=old['generators']
    C=checked([mix(G,t) for t in it.product(range(5),repeat=3)])
    assert len(C)==125 and step in C
    def line(x):return [mix([x,step],(1,a)) for a in range(5)]
    groups=list(map(line,reps))
    W=checked(C+sum(groups,[]))
    assert len(W)==155 and W==json.loads((OLD/'covering-code-5-10-5-upper-155.json').read_text())['seeds']
    assert W==re.findall(r'^    (\d{10})$',(OLD/'covering-code-5-10-5-upper-155.yml').read_text(),re.M)
    pos,_=full(folder,W,True)
    assert pos['min_private']>0 and pos['distances'][5]>0
    core,H=full(folder,C,False)
    assert len(H)==1000
    lin=folder/'linear.json'
    lin.write_text(json.dumps(dict(type='covering',q=5,n=10,R=5,seeds=['0'*10],generator=[list(map(int,g)) for g in G])))
    assert 'covered 78117/78125' in run(root+[lin],rc=1)
    assert set(sum([line(x) for x in H if x[0]=='0'],[]))==set(H)
    assert all(min(d(x,y) for y in C)>5 and min(d(x,y) for y in W)<=5 for x in H)
    owners={x:{i for i,g in enumerate(groups) if min(d(x,y) for y in g)<=5} for x in H}
    assert all(owners.values())
    print('baseline',pos,'core holes',len(H),flush=True)
    cut=groups[0][0]
    rest=[w for w in W if w!=cut]
    deleted,D=full(folder,rest,False)
    j=next(i for i in range(10) if cut[i]==D[0][i])
    alt=cut[:j]+str((int(cut[j])+1)%5)+cut[j+1:]
    edited,_=full(folder,rest+[alt],False)
    removed,U=full(folder,[w for w in W if w not in groups[0]],False)
    assert set(U)=={x for x in H if owners[x]=={0}}
    neg=dict(delete=deleted,change=edited,orbit=removed,core_only=core)
    print('destructive',[(k,v['missed']) for k,v in neg.items()],flush=True)
    tbl=[];cases=[];seen=set()
    for a in targets['cases']:
        deleted=tuple(a['drop'])
        assert deleted==tuple(sorted(set(deleted))) and deleted not in seen
        assert set(deleted)<=set(range(6)) and 1<=len(deleted)<=3
        seen.add(deleted)
        live={x for x in H if owners[x]<=set(deleted)}
        wt={}
        for x,w in a['lines'].items():
            assert type(w)==int and 0<w<1000000
            for y in line(x):
                assert y in live and y not in wt
                wt[y]=w
        assert all(wt.get(x,0)==wt.get(mix([x,step],[1,1]),0) for x in H)
        assert sum(wt.values())==a['total']
        assert (5*len(deleted)-1)*a['cap']<a['total']<=5*len(deleted)*a['cap']
        tbl.append(wt)
        cases.append(dict(drop=deleted,prefix=155-5*len(deleted),holes=len(live),total=a['total'],
                         capacity=a['cap'],minimum=5*len(deleted)))
    assert all(k in seen for n in (1,2) for k in it.combinations(range(6),n))
    # Mutate one full orbit of weights, preserving translation invariance.
    # Both independent engines must refute the original cap on the new table.
    bad=tbl[0].copy()
    for x in line(next(iter(bad))):bad[x]+=cases[0]['capacity']
    scored=score(folder,tbl+[bad])
    assert scored[-1][0]>cases[0]['capacity'] and scored[-1][2]==320249*sum(bad.values())
    neg['weight_mutation']=dict(claimed=cases[0]['capacity'],actual=scored[-1][0],rejected=True)
    for a,(hi,count,mass) in zip(cases,scored[:-1],strict=True):
        assert a['capacity']==hi and count>0 and mass==320249*a['total']
        a.update(peak_centres=count)
    print('weighted cases',len(cases),flush=True)
    slices=[]
    for i in range(6):
        labels={}
        for x in H:
            if owners[x]!={i}:continue
            L=line(x)
            assert all(y[8]==x[8] and owners[y]=={i} for y in L)
            assert all(d(y,z)==9 for y,z in it.combinations(L,2))
            labels.setdefault(x[8],x)
        if len(labels)==5:slices.append(dict(drop=i,representatives=labels))
    print('slice obstructions',len(slices),flush=True)
    proofs=[lean(folder,'Trade','155 ≤ (P ++ B).length','156 ≤ (P ++ B).length','noShorter'),
            lean(folder,'Slice','5 ≤ B.length := by','6 ≤ B.length := by','five')]
    return dict(baseline=pos,negative=neg,words=N,syndromes_covered_by_core=78117,core_residual=len(H),
                price_cases=cases,slice_obstructions=slices,lean=proofs)
def main():
    files=[Path(s) for s in ['records/duals.json','score.cpp','balls.cpp','audit.py','Slice.lean','Trade.lean',
                              '../verify.py','../r12_codex/verify_full.cpp','../r10_codex/sphere.cpp']]
    files.extend(OLD/x for x in ['parameters.json','covering-code-5-10-5-upper-155.json','covering-code-5-10-5-upper-155.yml'])
    snapshot={f:f.read_bytes() for f in files}
    with TemporaryDirectory(dir=Path('scratch').resolve()) as f:
        report=audit(Path(f))
    assert all(f.read_bytes()==data for f,data in snapshot.items())
    report.update(all_passed=True,inputs_unchanged=list(map(str,files)),auto_submit=False,
            cloud=0,kaggle=0,colab=0,lean_version='4.36.0',imports=['Init'],
            engines=['separable distance transform','explicit shells','full cube weighted Hamming scan','representative ball enumeration'])
    OUT.write_text(json.dumps(report,indent=2)+'\n')
    print('all_passed=true')
if __name__=='__main__':main()
