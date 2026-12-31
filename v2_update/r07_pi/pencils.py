"""A projective incidence screen, then an independent affine reconstruction.
Output is accepted as a candidate only; cold checks never import this module.
"""
import numpy as np
import itertools as it
import subprocess as sp
import json,time

start=time.monotonic()

def log(*a):print(*a,flush=True)
def digits(x,n):return np.asarray(x,dtype=np.int64)[...,None]//5**np.arange(n)%5
def words(A):return [''.join(map(str,row)) for row in A]
def iv(a):return pow(int(a),-1,5)
def span(G):return digits(np.arange(5**len(G)),len(G))@G%5

def rref(A):
    A=A.copy()%5;k=0;piv=[]
    for j in range(A.shape[1]):
        use=np.flatnonzero(A[k:,j])
        if not len(use):continue
        r=k+use[0];A[[r,k]]=A[[k,r]]
        A[k]=A[k]*iv(A[k,j])%5
        c=A[:,j].copy();c[k]=0;A=(A-c[:,None]*A[k])%5
        piv.append(j);k+=1
    assert k==len(A)
    return A,piv

def normal(X,A,cols):return (X-X[:,cols]@A)%5

def reps(X,A,cols):return np.unique(normal(X,A,cols),axis=0)

def radius():
    errors=[]
    for w in range(5):
        v=digits(np.arange(1),0) if w==0 else np.array(list(it.product(range(1,5),repeat=w)))
        for cols in it.combinations(range(11),w):
            e=np.zeros((len(v),11),dtype=int);e[:,cols]=v;errors.append(e)
    E=np.concatenate(errors);assert len(E)==95965
    return E

def patterns(E,H):
    # The systematic suffix removes the first four components. One further
    # prefix pivot accounts for the independent affine residual direction.
    t=E[:,7:].copy();x=(E-t@H[:4])%5
    if len(H)==5:
        p=np.flatnonzero(H[4])[0];assert H[4,p]==1
        t=np.c_[t,x[:,p]];x=(x-x[:,p,None]*H[4])%5
    assert np.array_equal((x+t@H)%5,E)
    hit=(-t)%5@5**np.arange(len(H));base=x[:,:7]@5**np.arange(7)
    order=base.argsort();base=base[order];hit=hit[order]
    sep=np.r_[0,1+np.flatnonzero(np.diff(base)),len(base)]
    return [(int(base[a]),hit[a:b]) for a,b in zip(sep[:-1],sep[1:])]

def emit(G,S,U,K,patch,limit):
    # Common stabilizer of original core and new patch, not necessarily
    # the full two-plane that generated the patch.
    A,cols=rref(K);T=span(A)
    core=(S[:,None,:]+span(G)[None,:,:]).reshape(-1,11)%5
    core_reps=reps(core,A,cols);assert len(core_reps)*len(T)==2500
    assert len(np.unique(np.concatenate([core,U]),axis=0))==len(core)+len(U)
    patch=reps(np.asarray(patch,dtype=int).reshape(-1,11),A,cols)
    full=(patch[:,None,:]+T[None,:,:]).reshape(-1,11)%5
    ok=np.zeros(len(U),dtype=bool)
    for c in full:ok|=np.count_nonzero(U-c,axis=1)<=4
    assert ok.all(),('uncovered',(~ok).sum())
    all_reps=np.unique(np.concatenate([core_reps,patch]),axis=0)
    val=len(all_reps)*len(T)
    if val<limit:
        log('WITNESS',json.dumps(dict(tag='q5a',G=words(A),seeds=words(all_reps),patch=[],size=val),separators=(',',':')))
        return val
    return limit

def centre(w):
    # Find one ball around a five-point line of support <=5. For support
    # exactly five, assign one agreement coordinate to each of the points.
    q=np.flatnonzero(w);assert 1<=len(q)<=5
    y=np.zeros(11,dtype=int)
    if len(q)==5:y[q]=w[q]*np.arange(5)%5
    return y

def single(G,S,U,E,best):
    for c in digits(np.arange(1,625),4):
        w=c@G%5
        if np.count_nonzero(w)<=5:
            K=G[c==0] if np.count_nonzero(c)==1 else np.delete(G,np.flatnonzero(c)[0],axis=0)
            return emit(G,S,U,K,[centre(w)],best)
    # If projection of the ball footprint is full, all translates by the
    # kernel of the functional cover the original 625 holes in 125 words.
    for x,idx in sorted(patterns(E,G),key=lambda p:-len(p[1])):
        if len(idx)<5:break
        pts=digits(idx,4)
        for a in digits(np.arange(1,625),4):
            p=np.flatnonzero(a)[0]
            if a[p]!=1:continue
            if len(set(pts@a%5))==5:
                K=np.delete((G-a[:,None]*G[p])%5,p,axis=0)
                return emit(G,S,U,K,[digits(x,11)],best)
    return best

def lift(m,a,u,b,v,missing,H,G,S,U,best):
    piv=[np.flatnonzero(row)[0] for row in m];assert np.array_equal(m[:,piv],np.eye(3))
    tail=[i for i in range(5) if i not in piv]
    F=np.eye(5,dtype=int)[tail];F[:,piv]=-m[:,tail].T%5
    assert not (F@m.T%5).any()
    L=F@H%5;translate=H[piv]
    x=(digits([a,b],11)+digits([u,v],3)@translate)%5
    add=[(t*y+d)%5 for t in range(1,5) for y in x for d in span(L)]
    K=L
    if F[:,4].any():
        k=np.flatnonzero(F[:,4])[0];j=1-k
        K=((L[j]-F[j,4]*iv(F[k,4])*L[k])%5)[None,:]
    if missing>=0:
        # Split only the exceptional fibre. Preserve a common line so the
        # certificate still admits a quotient verification in GF(5)^10.
        origin=digits(missing,3)@translate%5
        A,cols=rref(K);ws=span(L)
        for w in sorted(ws,key=np.count_nonzero):
            if not w.any():continue
            if len(K)==2:
                q=next(y for y in K if not (y==np.arange(5)[:,None]*w%5).all(1).any())
            else:
                if not normal(w[None,:],A,cols).any():continue
                q=K[0]
            if np.count_nonzero(w)<=5:
                extra=[centre(w)];factors=range(1,5) if missing else [0]
            elif missing==0 and np.count_nonzero(w)<=8:
                mid=w.copy();mid[np.flatnonzero(w)[4:]]=0
                extra=[mid,mid+2*w,4*w];factors=[0]
            else:continue
            K=q[None,:];add.extend((t*origin+z)%5 for t in factors for z in extra)
            break
        else:return best
    return emit(G,S,U,K,add,best)

def check(row,E,best,seconds):
    n,v,*rest=map(int,row.split()[1:]);gr=rest[:4];miss=rest[4:]
    assert len(miss)==n and n in (0,1,4,5)
    G=np.c_[digits(gr,7),np.eye(4,dtype=int)];S=np.arange(1,5)[:,None]*digits(v,11)%5
    U=(digits(miss,11)[:,None,:]+span(G)[None,:,:]).reshape(-1,11)%5
    if n==0:return emit(G,S,U,G,[],best)
    if n==1:
        assert miss==[0];return single(G,S,U,E,best)
    D=digits(max(miss),11);D=D*iv(D[np.flatnonzero(D)[0]])%5
    assert set(miss)=={int((i*D%5)@5**np.arange(11)) for i in range(5-n,5)}
    H=np.vstack([G,D]);pats=patterns(E,H);peak=max(len(t) for _,t in pats)
    target=25 if n==4 else 32;cut=max(1,target-1-peak)
    # One representative of each nonzero scalar orbit of base centres.
    keep=[(x,p) for x,p in pats if len(p)>=cut and (not x or digits(x,7)[np.flatnonzero(digits(x,7))[0]]==1)]
    log('KERNEL',v,gr,'holes',n,'peak',peak,'eligible',len(keep),'cut',cut)
    if 2*peak<target-1:return best
    raw=[f'{n} {peak} {len(keep)}']+[f'{x} {len(p)} '+' '.join(map(str,p)) for x,p in keep]
    p=sp.run(['./quotient',str(seconds)],input='\n'.join(raw)+'\n',capture_output=True,text=True,timeout=seconds+40,check=True)
    for line in p.stdout.splitlines():
        if line.startswith('ORBIT '):
            vals=list(map(int,line.split()[1:]));m=np.array(vals[:15]).reshape(3,5)
            prev=best;best=lift(m,*vals[15:],H,G,S,U,best)
            if best<prev:log('IMPROVED',best,line)
        else:log(line)
    return best

def main():
    for k in ('pencils','quotient'):
        sp.run(['g++','-O3','-std=c++17','-march=native',k+'.cpp','-o',k],timeout=90,check=True)
    scan=sp.run(['./pencils','1100'],capture_output=True,text=True,timeout=1220)
    print(scan.stdout,scan.stderr,flush=True);scan.check_returncode()
    assert scan.stdout.count('FIXED ')==3 and 'ONE_ENTRY_DONE' in scan.stdout
    rows=[r for r in scan.stdout.splitlines() if r.startswith('PENCIL ')]
    E=radius();best=2725;seen=set();extra=time.monotonic()
    for r in sorted(rows,key=lambda s:int(s.split()[1])):
        # Same base and affine residue may arise from distinct deleted colours.
        tok=r.split();key=(tok[1],*tok[3:]);n=int(tok[1])
        if key in seen:continue
        if time.monotonic()-extra>=1050 or best==2500:break
        seen.add(key);best=check(r,E,best,95)
    log('PENCILS_DONE','raw',len(rows),'tested',len(seen),'best',best,'seconds',round(time.monotonic()-start,2))

if __name__=='__main__':main()
