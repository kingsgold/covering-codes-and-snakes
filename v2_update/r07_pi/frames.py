"""Classification diagnostics, with candidate reconstruction separate from the sieve."""
import json, time, subprocess as sp
import numpy as np
from profiles import sphere

start=time.monotonic()

def digits(x,q,k):return np.asarray(x,dtype='i8')[...,None]//q**np.arange(k)%q

def emit(label,G,S,q):
    words=lambda X:[''.join(map(str,row)) for row in X]
    assert len(set(words(S)))==len(S)
    print('WITNESS',json.dumps(dict(tag=label,G=words(G),seeds=words(S),patch=[],size=len(S)*q**len(G)),separators=(',',':')),flush=True)

def four(g,v,m,record):
    # GF(4) = GF(2)[a]/(a^2+a+1); output words, never a Z/4 generator.
    mul=np.array([[0,0,0,0],[0,1,2,3],[0,2,3,1],[0,3,1,2]])
    G=np.c_[digits(g,4,7),np.eye(3,dtype=int)]
    T=digits(np.arange(64),4,3)
    K=np.bitwise_xor.reduce(mul[T[:,:,None],G],axis=1)
    A=mul[1:,digits(v,4,10)]
    core=(K[None,:,:]^A[:,None,:]).reshape(-1,10)
    d=digits(np.arange(4**7),4,10)
    hits=np.zeros((len(d),64),dtype=bool)
    for j,x in enumerate(K):hits[:,j]=np.count_nonzero(x^d,axis=1)<=4
    C=hits.any(axis=1);idx=A@4**np.arange(10)
    missing=np.flatnonzero(~np.logical_or.reduce([C[np.arange(len(C))^x] for x in idx]))
    assert len(missing)==m
    if not m:
        emit('planes',[],core,4);return 192
    # A singleton residual is necessarily zero by GF(4)* invariance.
    assert m==1 and missing[0]==0
    peak=hits.sum(axis=1);cap=int(peak.max());print('SINGLETON gf4 peak',cap,flush=True)
    if cap*(record-193)<64:return record
    # Local changes only on the residual 64 words. Translation by a kernel
    # word induces XOR on the 64 column labels of the hit matrix.
    ix=np.flatnonzero(peak>=3);weights=hits[ix].astype(np.int16);rng=np.random.default_rng(413)
    lut=np.arange(64)[:,None]^np.arange(64)[None,:]
    for _ in range(10):
        open_=np.ones(64,bool);extra=[]
        while open_.any() and 193+len(extra)<record:
            if open_.sum()<=2:extra.append(K[np.flatnonzero(open_)[0]])
            else:
                count=weights@open_[lut].astype(np.int16);mx=count.max()
                if mx*(record-193-len(extra))<open_.sum():break
                wins=np.flatnonzero(count==mx);i,j=divmod(int(rng.choice(wins)),64)
                extra.append(d[ix[i]]^K[j])
            open_&=np.count_nonzero(K^extra[-1],axis=1)>4
        if not open_.any():
            S=np.concatenate([core,np.array(extra)]);record=len(S);emit('planes',[],S,4)
    return record

def five(g,m,record):
    G=np.c_[digits(g,5,7),np.eye(3,dtype=int)];B=sphere(np.c_[np.eye(7,dtype=int),-G[:,:7].T],5)
    U=np.argwhere(~B);assert len(U)==m
    if m==0:
        emit('q5c',G,np.zeros((1,10),dtype=int),5);return 125
    if record<=150:return record
    # All order-25 translation subgroups of this kernel. Project one new
    # orbit down on the surviving five rows per uncovered base syndrome.
    T=digits(np.arange(125),5,3);x=digits(np.arange(5**7),5,7);wt=np.count_nonzero(x,axis=1)
    V=(np.pad(U,((0,0),(0,3)))[:,None,:]+T@G)%5
    ids=[];cols=[]
    for j,y in enumerate(V.reshape(-1,10)):
        i=((x[wt<=5-np.count_nonzero(y[7:])]+y[:7])%5)@5**np.arange(7)
        ids.append(i);cols.append(np.full(len(i),j,dtype=np.int32))
    idx=np.concatenate(ids);col=np.concatenate(cols)
    if np.bincount(idx).max()<5*m:return record
    for h in T[1:]:
        p=np.flatnonzero(h)[0]
        if h[p]!=1:continue
        offsets=5*(col//125)+(T@h%5)[col%125]
        masks=np.zeros(len(x),dtype='u8')
        np.bitwise_or.at(masks,idx,np.uint64(1)<<offsets.astype('u8'))
        valid=np.flatnonzero(masks==(1<<(5*m))-1)
        if not len(valid):continue
        sub=np.delete((G-h[:,None]*G[p])%5,p,axis=0)
        q=digits(int(valid[0]),5,10)
        patch=(digits(np.arange(25),5,2)@sub+q)%5
        assert np.logical_or.reduce([np.count_nonzero(V-y,axis=2)<=5 for y in patch]).all()
        S=np.vstack([np.arange(5)[:,None]*G[p]%5,q]);emit('q5c',sub,S,5);return 150
    return record

def main():
    sp.run(['g++','-O3','-std=c++17','-march=native','frames.cpp','-o','frames'],timeout=90,check=True)
    p=sp.run(['./frames'],text=True,capture_output=True,timeout=850)
    print(p.stdout,p.stderr,flush=True);p.check_returncode()
    assert p.stdout.count('MINIMUM q=')==2 and 'CONTROL q=5 missing=8' in p.stdout
    rows=[list(map(int,s.split()[1:])) for s in p.stdout.splitlines() if s.startswith('FRAME ')]
    best4,best5=208,162;extra=time.monotonic()
    for q,m,v,*g in sorted(rows,key=lambda r:r[1]):
        if time.monotonic()-extra>280:break
        if q==4 and m<=1 and best4>192:best4=four(g,v,m,best4)
        if q==5 and m<=8 and best5>125:best5=five(g,m,best5)
    print('FRAMES_DONE',best4,best5,'seconds',round(time.monotonic()-start,3),flush=True)

if __name__=='__main__':main()
