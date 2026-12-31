"""Read the frozen witness only. Compile two independent full-space checks
and replay the proof without using construction or search routines."""
from pathlib import Path
import itertools as it
import json,os,re,subprocess as sp,tempfile,sys
if not __debug__:raise RuntimeError('assertions must be enabled')
R=Path('records')
B=Path('lead_audit')
def run(cmd,expected=0,data=None):
    p=sp.run(cmd,input=data,capture_output=True,text=True,timeout=105)
    if p.returncode!=expected:
        print(str(cmd[0]),p.returncode,(p.stdout+p.stderr)[:750],file=sys.stderr)
        raise RuntimeError('unexpected exit')
    return p.stdout+p.stderr
def payload(path):
    return json.loads(path.read_text())
def dist(a,b):
    return sum(x!=y for x,y in zip(a,b,strict=True))
def mix(words,coef):
    return ''.join(str(sum(int(i)*j for i,j in zip(col,coef,strict=True))%5) for col in zip(*words,strict=True))
def wc(words):
    assert len(words)==len(set(words)) and all(re.fullmatch('[0-4]{10}',w) for w in words)
    return sorted(words)
def fmt(x):
    return ''.join(map(str,x))
def read(R=R):
    y,=R.glob('covering-*.yml')
    t=re.fullmatch(r"constant: covering-code-5-10-5\nbound: upper\nvalue: (\d+)\nkind: witness\nwitness:\n  format: codewords\n  data: \|\n((?:    [0-4]{10}\n)+)date: '2026-12-29'\nnotes: [^\n]+\n",y.read_text())
    assert t
    W=t[2].split()
    assert wc(W)==W and len(W)==int(t[1])<158 and y.stem=='covering-code-5-10-5-upper-'+t[1]
    assert payload(y.with_suffix('.json'))==dict(type='covering',q=5,n=10,R=5,seeds=W)
    pars=payload(R/'parameters.json')
    G=pars['generators']
    C=wc([mix(G,k) for k in it.product(range(5),repeat=3)])
    step=pars['step']
    assert step in C and step!='0'*10
    patch=wc([mix([a,step],[1,j]) for a in pars['representatives'] for j in range(5)]+pars['free'])
    assert W==wc(C+patch)
    fields,free=(R/'solution.txt').read_text().strip().split('+')
    label,k,h,*ids=fields.split()
    assert label=='SOLVED' and k=='1' and G==['1231211100','1110014010','0001111001']
    def decode(a):
        v=int(a)
        assert 0<=v<5**10
        coeff=[v//(5**i)%5 for i in range(10)]
        return mix([fmt(coeff[:7])+'000']+G,[1]+coeff[7:])
    assert decode(int(h)*5**7)==step
    assert list(map(decode,ids))==pars['representatives']
    assert list(map(decode,free.split()))==pars['free']
    return W,C,patch,G
def compile_cpp(folder):
    for name,src in [('distance','verify_full.cpp'),('balls','../r10_codex/sphere.cpp')]:
        run(['g++','-std=c++20','-O3',str(Path(src).resolve()),'-o',folder/name])
def check(folder,words,ok):
    data='\n'.join(wc(words))+'\n'
    d,b=[json.loads(run([folder/name],0 if ok else 2,data)) for name in ('distance','balls')]
    assert len(words)==b['size']==d['size']
    h=d['distances']
    assert len(h)==11 and sum(h)==5**10 and h[0]==len(words)
    holes=d['holes']
    assert h[:6]+[len(holes)]==b['shells_and_misses'] and len(holes)==sum(h[6:])
    assert b['first_miss']==(holes[0] if holes else None)
    assert b['incidence']==len(words)*320249 and ok==(not holes)
    assert all(min(dist(x,y) for y in words)>5 for x in holes)
    if ok:assert h[5]>0 and b['min_private']>0
    return dict(size=len(words),distances=h,missed=len(holes),first=b['first_miss'],min_private=b['min_private'],incidence=b['incidence'],engines_agree=True),holes
def prove(folder,C,H,P):
    src=Path('Cover.lean').read_text()
    assert re.findall(r'^import (.+)$',src,re.M)==['Init']
    assert not re.search(r'\b(sorry|admit|native_decide|axiom|unsafe|implemented_by|extern)\b',src)
    def literals(t):
        return [''.join(s.split(', ')) for s in re.findall('⟨([0-4](?:, [0-4]){9})⟩',t)]
    assert literals(src.split('def part0')[0])==C
    chunks=re.findall(r'def part(\d+) : Word × List Word := (.*?)\n\ntheorem ok',src,re.S)
    assert len(chunks)==len(P)
    residual=[]
    for j,(idx,data) in enumerate(chunks):
        y,*X=literals(data)
        assert int(idx)==j and y==P[j] and X and all(dist(x,y)<=5 for x in X)
        residual.extend(X)
    assert wc(residual)==H
    assert '  ['+', '.join('part'+str(i) for i in range(len(P)))+']' in src
    version=run(['lean','--version'])
    assert 'version 4.36.0,' in version
    os.environ['LEAN_PATH']=str(folder)
    def lean(name,text,status):
        (folder/(name+'.lean')).write_text(text)
        p=sp.run(['lean','-j1','-o',name+'.olean',name+'.lean'],cwd=folder,text=True,capture_output=True,timeout=90)
        log=p.stdout+p.stderr
        Path('logs',name+'.log').write_text(log)
        assert p.returncode==status,log[:500]
        return log
    out=lean('Cover',src,0)
    ax={}
    for name in ['sizes','patch_covers','assemble']:
        m=re.search(r"'Cover\."+name+r"' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])",out)
        assert m,out[:450]
        ax[name]=(m[1] or '').split(', ') if m[1] else []
        assert set(ax[name])<={'propext','Classical.choice','Quot.sound'}
    p=sp.run(['leanchecker','-v','Cover'],cwd=folder,text=True,capture_output=True,timeout=90)
    Path('logs/kernel.log').write_text(p.stdout+p.stderr)
    assert p.returncode==0,(p.stdout+p.stderr)[-450:]
    y,x,*_=literals(chunks[0][1])
    bad='⟨'+', '.join(str((int(c)+1)%5) for c in y)+'⟩'
    old='⟨'+', '.join(x)+'⟩'
    text=src.replace(chunks[0][1],chunks[0][1].replace(old,bad,1),1)
    log=lean('Corrupt',text,1)
    badline=text[:text.index('theorem ok0 :')].count('\n')+1
    assert f'Corrupt.lean:{badline}:' in log and 'error' in log and ('false' in log or 'failed' in log),log[:400]
    return dict(version='4.36.0',imports=['Init'],axioms=ax,kernel_exit=0,corrupt_residual_rejected=True,checked_assignments=len(H),scope='literal patch coverage and conditional assembly')
def audit(folder):
    assert 'SELF_TEST_PASS' in run([sys.executable,'-B','../verify.py','--self-test'])
    compile_cpp(folder)
    W,C,P,G=read()
    pos,_=check(folder,W,True)
    print('positive',pos,flush=True)
    neg={}
    chosen=P[-1]
    core,H=check(folder,C,False)
    assert len(H)==1000
    singles=[x for x in H if [y for y in P if dist(x,y)<=5]==[chosen]]
    assert singles
    i=next(i for i in range(10) if chosen[i]==singles[0][i])
    z=chosen[:i]+str((int(chosen[i])+1)%5)+chosen[i+1:]
    sub=[y for y in W if y!=chosen]
    neg['delete'],_=check(folder,sub,False)
    neg['change'],_=check(folder,sub+[z],False)
    neg['change'].update(old=chosen,new=z)
    neg['core_only']=core
    params=payload(R/'parameters.json')
    first={mix([params['representatives'][0],params['step']],[1,j]) for j in range(5)}
    neg['remove_orbit'],_=check(folder,sorted(set(W)-first),False)
    print('negative',[(k,v['missed']) for k,v in neg.items()],flush=True)
    root=folder/'linear.json'
    root.write_text(json.dumps(dict(type='covering',q=5,n=10,R=5,seeds=['0'*10],generator=G)))
    error=run([sys.executable,'-B','../verify.py',root],1)
    assert re.search(r'Uncovered syndrome .*\(covered 78117/78125\)',error)
    assert len(C)*78117+len(H)==5**10
    assert len([x for x in H if x.endswith('000')])==8
    print('missing cosets', [x for x in H if x.endswith('000')], flush=True)
    assert all(min(dist(x,y) for y in P)<=5 for x in H)
    print('root core and 1000 residuals OK',flush=True)
    alternatives={}
    for subdir in sorted(r for r in R.iterdir() if r.is_dir()):
        w,c,p,g=read(subdir)
        assert C==c and G==g and all(any(dist(x,y)<=5 for y in p) for x in H)
        out,_=check(folder,w,True)
        data=payload(subdir/'parameters.json')
        m=data['free'] or p[-1:]
        trimmed=[x for x in w if x not in m]
        drop,_=check(folder,trimmed,False)
        delete,_=check(folder,[x for x in w if x!=m[-1]],False)
        a=m[-1]
        y=next(x for x in H if [k for k in p if dist(x,k)<=5]==[a])
        i=next(j for j in range(10) if a[j]==y[j])
        b=a[:i]+str((int(a[i])+1)%5)+a[i+1:]
        change,_=check(folder,[x for x in w if x!=a]+[b],False)
        change.update(old=a,new=b)
        alternatives[subdir.name]=dict(positive=out,negative=dict(delete=delete,change=change,remove_tail=drop))
        print(subdir.name,out,'negative counts',delete['missed'],change['missed'],drop['missed'],flush=True)
    lean=prove(folder,C,H,P)
    print('Lean kernel and mutation OK',flush=True)
    return dict(positive=pos,negative=neg,other_constructions=alternatives,root=dict(self_test=True,core_syndromes=78117,total_syndromes=78125,explicit_residual_words=len(H)),lean=lean)
def main():
    paths=sorted(x for x in R.rglob('*') if x.is_file())+[Path(f) for f in ['audit.py','Cover.lean','verify_full.cpp','../r10_codex/sphere.cpp','../verify.py','construct.py','make_proof.py','cpu','cold.sh','quotient.hpp','scan.cpp','exchange.cpp','patch.cpp','planes.cpp','plane_patch.cpp','logs/exchange.log','logs/patch.log']]
    before={f:f.read_bytes() for f in paths}
    with tempfile.TemporaryDirectory(dir=Path('scratch').resolve()) as d:
        result=audit(Path(d))
    assert all(f.read_bytes()==v for f,v in before.items())
    result.update(all_passed=True,auto_submit=False,cloud=0,kaggle=0,colab=0,inputs_unchanged=list(map(str,paths)),engines=['separable minimum distance','explicit sphere enumeration'],improvement=158-result['positive']['size'])
    (B/'audit_r12_codex.json').write_text(json.dumps(result,indent=2)+'\n')
    print('all_passed=true')
if __name__=='__main__':main()
