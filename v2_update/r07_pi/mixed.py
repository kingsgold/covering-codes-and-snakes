"""Suborbit repair with affine residual translations. Runs on a private CPU kernel."""
import subprocess as sp, json, time
from itertools import product
import numpy as np
from profiles import load,words,sphere

t0=time.monotonic()
log=lambda *x:print(*x,flush=True)
def digits(x,w):return np.asarray(x)[...,None]//(5**np.arange(w))%5

def facts(tag):
    G,S,R,u=load(tag); k,n=G.shape;r=n-k
    B=sphere(np.c_[np.eye(r,dtype=int),-G[:,:r].T],R)
    U=np.argwhere(~np.logical_or.reduce([np.roll(B,x[:r],axis=tuple(range(r))) for x in S]))
    assert len(U)==u
    T=digits(np.arange(5**k),k)
    V=(np.pad(U,((0,0),(0,k)))[:,None,:]+(T@G)[None,:,:])%5
    # Find every pair (centre x with systematic suffix 0, hit (u,t)).
    # With t fixed the prefix discrepancy must fit in R-weight(t).
    ar=digits(np.arange(5**r),r)
    wt=(ar!=0).sum(1)
    Ii=[];Jj=[]
    for j,v in enumerate(V.reshape(-1,n)):
        candidates=ar[wt<=R-np.count_nonzero(v[r:])]
        ind=((candidates+v[:r])%5)@(5**np.arange(r))
        Ii.append(ind);Jj.append(np.full(len(ind),j,dtype=np.int32))
    ii=np.concatenate(Ii);jj=np.concatenate(Jj)
    log('base',tag,'incidence',len(ii),'peak',np.bincount(ii).max())
    return G,S,R,T,V,ii,jj

def normal_rows(T):
    for h in T[1:]:
        if h[np.flatnonzero(h)[0]]==1:yield h

def emit(tag,G,S,sub,reps,patches,U,R):
    GS=(S[:,None,:]+reps[None,:,:])%5
    seed=np.concatenate((GS.reshape(-1,S.shape[1]),patches))
    T=digits(np.arange(5**len(sub)),len(sub))
    full=(patches[:,None,:]+(T@sub)[None,:,:])%5
    U=U.reshape(-1,S.shape[1]);ok=np.zeros(len(U),bool)
    for p in full.reshape(-1,S.shape[1]):ok|=(p!=U).sum(1)<=R
    assert ok.all() and len(set(words(seed)))==len(seed)
    log('WITNESS',json.dumps(dict(tag=tag,G=words(sub),seeds=words(seed),patch=[],size=len(seed)*len(T)),separators=(',',':')))

