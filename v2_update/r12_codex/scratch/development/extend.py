from pathlib import Path
p=Path("audit.py")
s=p.read_text().replace('def read():','def read(R=R):')
s=s.replace("    return W,C,patch,G","""    fields,free=(R/'solution.txt').read_text().strip().split('+')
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
    return W,C,patch,G""")
s=s.replace("    lean=prove(folder,C,H,P)","""    alternatives={}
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
    lean=prove(folder,C,H,P)""")
s=s.replace("return dict(positive=pos,negative=neg,root", "return dict(positive=pos,negative=neg,other_constructions=alternatives,root")
s=s.replace("paths=sorted(R.iterdir())+","paths=sorted(x for x in R.rglob('*') if x.is_file())+")
s=s.replace("'make_proof.py','cpu','cold.sh'","'make_proof.py','cpu','cold.sh','quotient.hpp','scan.cpp','exchange.cpp','patch.cpp','planes.cpp','plane_patch.cpp','logs/exchange.log','logs/patch.log'")
p.write_text(s)
