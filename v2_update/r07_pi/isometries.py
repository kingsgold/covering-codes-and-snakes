"""Projective stabilizers of the three extremal rank-3 length-10 kernels.
Scan residual-preserving monomial groups; use a separate C++ orbit enumerator.
"""
import itertools as it,json,subprocess as sp,time
import numpy as np
from profiles import sphere

start=time.monotonic()
D=tuple(range(10));one=(1,)*10;identity=(D,one)

def digits(x,k):return np.asarray(x,dtype=np.int64)[...,None]//5**np.arange(k)%5
def enc(x):return x@5**np.arange(x.shape[-1])
def apply(x,g):return x[...,list(g[0])]*g[1]%5

def compose(g,h):
    p,a=g;q,b=h
    return tuple(p[i] for i in q),tuple(a[i]*y%5 for i,y in zip(q,b))

def automorphisms(G):
    # Images of the three systematic columns determine a row transformation.
    # Every monomial action below preserves the full linear core.
    lookup={}
    for i,x in enumerate(G.T):
        for t in range(1,5):
            y=tuple(x*t%5);assert y not in lookup
            lookup[y]=(i,t)
    group=set()
    for ix in it.permutations(D,3):
        cols=G[:,ix]
        for a,b in it.product(range(1,5),repeat=2):
            M=cols*[1,a,b];m=M.T
            if not ((m[0]@np.cross(m[1],m[2]))%5):continue
            act=M@G%5
            try:images=[lookup[tuple(x)] for x in act.T]
            except KeyError:continue
            p,t=zip(*images);assert len(set(p))==10
            for k in range(1,5):
                u=p,tuple(int(k*x%5) for x in t)
                assert np.array_equal(apply(G,u),act*k%5)
                group.add(u)
    assert identity in group
    return sorted(group)

def subgroups(group):
    ix={g:i for i,g in enumerate(group)};n=len(group)
    table=[[ix[compose(g,h)] for h in group] for g in group]
    def close(seed):
        known={ix[identity]};queue=list(known)
        for x in queue:
            for j in seed:
                y=table[x][j]
                if y not in known:known.add(y);queue.append(y)
        return tuple(sorted(known))
    candidates={tuple(range(n))}
    for i in range(n):
        candidates.add(close([i]))
        for j in range(i):candidates.add(close([i,j]))
    # Conjugacy by a coordinate isometry preserves the orbit-cover question.
    inv=[table[x].index(ix[identity]) for x in range(n)]
    seen=set()
    for ids in sorted(candidates,key=lambda h:(-len(h),h)):
        if ids in seen or len(ids)<12:continue
        for k in range(n):seen.add(tuple(sorted(table[k][table[i][inv[k]]] for i in ids)))
        yield [group[i] for i in ids]

def solve(G,limit):
    T=digits(np.arange(125),3);core=T@G%5
    B=sphere(np.c_[np.eye(7,dtype=int),-G[:,:7].T],5)
    U=np.argwhere(~B);assert len(U)==8
    raw=(np.pad(U,((0,0),(0,3)))[:,None,:]+core).reshape(-1,10)%5
    idx={int(x):j for j,x in enumerate(enc(raw))};assert len(idx)==1000
    group=automorphisms(G);sub=list(subgroups(group))
    print('MONOMIAL',enc(G[:,:7]).tolist(),'order',len(group),'selected subgroups',list(map(len,sub)),flush=True)
    for H in sub:
        if time.monotonic()>limit:break
        perm=np.array([[idx[int(x)] for x in enc(apply(raw,h))] for h in H])
        labels=np.unique(perm.min(axis=0),return_inverse=True)[1].ravel()
        assert np.array_equal(labels[perm],np.broadcast_to(labels,perm.shape))
        n=int(labels.max()+1)
        if n>256:continue
        lines=[f'{len(H)} {n}',' '.join(map(str,enc(core[:,:7]))),' '.join(map(str,enc(U))),' '.join(map(str,labels))]
        for p,t in H:lines.append(' '.join(map(str,(*p,*t))))
        budget=max(2,min(28,int(limit-time.monotonic())))
        res=sp.run(['./isometries',str(budget)],input='\n'.join(lines)+'\n',text=True,capture_output=True,timeout=budget+35)
        if res.stderr:print(res.stderr,flush=True)
        res.check_returncode()
        for line in res.stdout.splitlines():
            print('GROUP',len(H),'rows',n,line,flush=True)
            if not line.startswith('CENTRES '):continue
            bases=digits(list(map(int,line.split()[1:])),10)
            patch=np.unique(np.concatenate([apply(bases,g) for g in H]),axis=0)
            assert len(patch)<=36 and np.logical_or.reduce([np.count_nonzero(raw-y,axis=1)<=5 for y in patch]).all()
            code=np.vstack((core,patch));assert len(np.unique(code,axis=0))==len(code)
            print('WITNESS',json.dumps(dict(tag='q5c',G=[],seeds=[''.join(map(str,c)) for c in code],patch=[],size=len(code))),flush=True)
            return True
    return False

def main():
    sp.run(['g++','-O3','-std=c++17','-march=native','isometries.cpp','-o','isometries'],check=True,timeout=90)
    for x in [(20211,65656,19500),(59586,35031,19500),(36286,72631,19525)]:
        G=np.c_[digits(x,7),np.eye(3,dtype=int)]
        if solve(G,time.monotonic()+170):break
    print('ISOMETRIES_DONE',round(time.monotonic()-start,2),flush=True)

if __name__=='__main__':main()
