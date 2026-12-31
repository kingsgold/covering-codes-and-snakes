"""Convert returned witnesses to standalone certificates. This only formats/expands data."""
import json, sys, os
from itertools import product
from pathlib import Path
import yaml

RMAP={'q5a':4,'q5b':4,'q5c':5,'q5d':4,'q5e':5,'q5f':2,'b1':4,'b2':4,'b3':4,'r15':4,'w6':4,'planes':4}
def expand(q,G,S):
    for s in S:
        for coeff in product(range(q),repeat=len(G)):
            yield ''.join(str((int(x)+sum(int(r[j])*c for r,c in zip(G,coeff)))%q) for j,x in enumerate(s))

def export(args):
    root=Path(__file__).resolve().parent
    folder=root/os.getenv('CERT_SUBDIR','records')
    assert root in folder.resolve().parents
    folder.mkdir(parents=True,exist_ok=True)
    best={}
    for name in args:
        log=root/'kaggle'/name/'out'/'result.txt'
        if not log.is_file():log=root/'logs'/(name+'.log')
        if not log.is_file():log=root/'inputs'/(name+'.log')
        for line in log.read_text().splitlines():
            if line.startswith('WITNESS '):
                item=json.loads(line.split(' ',1)[1])
                tag=item['tag']; G=item['G']; S=item['seeds']; P=item['patch']
                q=5 if tag.startswith('q5') else 4
                n=len(S[0]); R=RMAP[tag]; value=item['size']
                key=f'covering-code-{q}-{n}-{R}'
                if key in best and best[key][0]<=value:continue
                if P:
                    S=sorted([*expand(q,G,S),*P]);G=[]
                assert len(set(S))==len(S) and value==len(S)*q**len(G)
                w={'format':'codewords','data':'\n'.join(S)+'\n'}
                if G:w['linear']=G
                note=(f'{len(S)} cosets of a dimension-{len(G)} code over GF({q}); refined translation orbits.' if G else f'Explicit radius-{R} covering over {q} symbols, {len(S)} distinct words.')
                best[key]=value,'upper',w,note,name,tag
            elif line.startswith(('PATH ','COIL ')):
                label,ns,ls,s=line.split(); n=int(ns); value=int(ls); tr=s.removeprefix('TS=')
                assert len(tr)==value
                key=('coil' if label=='COIL' else 'snake')+f'-in-the-box-{n}'
                if key in best and best[key][0]>=value: continue
                best[key]=value,'lower',{'format':'transitions','file':f'{key}-lower-{value}.txt'},'Induced cycle with closing edge.' if label=='COIL' else 'Induced path length in edges; transitions are zero-based.',name,tr
    for key,(value,side,w,note,name,src) in best.items():
        file=folder/f'{key}-{side}-{value}.yml'
        obj=dict(constant=key,bound=side,value=value,kind='witness',witness=w,date='2026-12-27',notes=note)
        if side=='lower':
            p=folder/w['file']
            if p.exists():assert ''.join(p.read_text().split())==src
            else:p.write_text('\n'.join(src[i:i+90] for i in range(0,len(src),90))+'\n')
        class Block(yaml.SafeDumper): pass
        Block.add_representer(str,lambda d,s: d.represent_scalar('tag:yaml.org,2002:str',s,style='|' if '\n' in s else None))
        if file.exists():assert yaml.safe_load(file.read_text())==obj
        else:file.write_text(yaml.dump(obj,Dumper=Block,sort_keys=False))
        print(name,file.name,src if side=='upper' else 'path')

if __name__=='__main__':export(sys.argv[1:])
