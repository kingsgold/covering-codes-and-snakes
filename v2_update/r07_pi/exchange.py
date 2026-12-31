"""Exact restrictions on changing the 2500-word witness, not a global bound.
The C++ code counts pairs of errors in transformed coordinates. The independent
replay below uses full physical coordinates and integer Hamming-ball recurrences.
"""
from pathlib import Path
from itertools import product,combinations
import json,time,subprocess as sp
import numpy as np

start=time.monotonic()
Q=5**7;T=5**4

def digits(x,n):return np.asarray(x,dtype=np.int64)[...,None]//5**np.arange(n)%5
def encode(x):return x@5**np.arange(x.shape[-1])
def words(xs):return [''.join(map(str,z)) for z in xs]
def ball():
    out=[np.zeros((1,11),dtype=np.int32)]
    for k in range(1,5):
        changes=np.array(list(product(range(1,5),repeat=k)))
        for cols in combinations(range(11),k):
            w=np.zeros((4**k,11),dtype=np.int32);w[:,cols]=changes;out.append(w)
    E=np.concatenate(out);assert len(E)==95965
    return E

def verify_parent(row,expected,E):
    # One physical word and exactly two covering centres already suffice for
    # the deletion obstruction. Independently also check the complete histogram.
    idx,m,x,twos=expected
    v=digits(row[0],11);G=np.c_[digits(row[1:],7),np.eye(4,dtype=int)]
    B=np.vstack([G,v]);C=digits(np.arange(3125),5)@B%5
    target=digits(x,11);pair=C[np.count_nonzero(C-target,axis=1)<=4]
    assert len(pair)==m
    delta=(E[:,:7]-E[:,7:]@G[:,:7])%5
    p=np.flatnonzero(v)[0];t=delta[:,p]*pow(int(v[p]),-1,5)%5
    r=encode(np.delete((delta-t[:,None]*v[:7])%5,p,axis=1))
    num=np.bincount(r,minlength=15625)
    assert num.min()==m and np.count_nonzero(num==2)==twos
    if m==2:
        print('PAIR',idx,words([target,*pair]),twos,flush=True)
        return
    print('NO_PAIR',idx,m,flush=True)
    # Only a parent without a double fibre can lose six out of 25 classes.
    # Project to two coordinates; every translate of a fibre must escape the
    # deletion mask. Normalize one deleted point to zero by translation.
    attempt(B,r,t,E[:,7:])

def attempt(B,r,t,suffix):
    order=r.argsort();r=r[order];cuts=np.r_[0,np.flatnonzero(np.diff(r))+1,len(r)]
    masks=np.fromiter((1+sum(1<<int(a) for a in u) for u in combinations(range(1,25),5)),dtype='u4')
    group=digits(np.arange(25),2);tr=encode((group[:,None,:]+group[None,:,:])%5)
    for h in digits(np.arange(1,T),4):
        p=np.flatnonzero(h)[0]
        if h[p]!=1:continue
        ids=(t+5*(suffix@h%5))[order];M=np.bitwise_or.reduceat(np.uint32(1)<<ids.astype('u4'),cuts[:-1])
        counts=np.array([int(x).bit_count() for x in M])
        if counts.min()<=2:continue
        remaining=masks
        for i in counts.argsort():
            if not len(remaining) or counts[i]>6:break
            pts=ids[cuts[i]:cuts[i+1]]
            for shift in tr:
                # Centre coordinates are target - error.
                loc=shift[encode((-group[pts])%5)]
                f=np.bitwise_or.reduce(np.uint32(1)<<loc.astype('u4'))
                remaining=remaining[(remaining&f)!=f]
                if not len(remaining):break
        if not len(remaining):continue
        k=np.delete((B[:4]-h[:,None]*B[p])%5,p,axis=0)
        S=group[[j for j in range(25) if not (int(remaining[0])>>j)&1]]@B[[4,p]]%5
        assert len(S)==19
        print('WITNESS',json.dumps(dict(tag='q5a',G=words(k),seeds=words(S),patch=[],size=2375)),flush=True)
        return

def physical_counts(private):
    # Each point contributes once to each centre at distance <=4. Process
    # coordinates without quotienting, reducing mod 5 only on symbol labels.
    q=np.zeros((5,)*11,dtype=np.int32);q[tuple(private[:,::-1].T)]=1
    A=[q]+[q.copy() for _ in range(4)]
    for i in range(11):
        for j in range(4,0,-1):
            A[j]-=A[j-1]
            A[j]+=A[j-1].sum(axis=i,dtype=np.int32,keepdims=True)
    H=A[4].reshape(T,Q)
    assert H[0,0]==len(private) and H.sum()==len(private)*95965
    return H

def verify_caps(row,E,claim):
    v=digits(row[0],7);G=digits(row[1:],7)
    sy=(E[:,:7]-E[:,7:]@G)%5;cnt=np.bincount(encode(sy),minlength=Q)
    cover=sum(cnt[encode((sy+(1-t)*v)%5)] for t in range(1,5))
    private=E[cover==1];p=len(private)
    assert p==claim['PRIVATE'][0] and p>0
    H=physical_counts(private)
    for j,shift in enumerate(digits(np.arange(T),4)@G%5):
        H[j]=np.roll(H[j].reshape((5,)*7),-shift[::-1],axis=tuple(range(7))).ravel()
    X=np.ascontiguousarray(H.T);del H
    X.sort(axis=1);X=X[:,::-1]
    eligible=np.ones(Q,dtype=bool);eligible[encode(np.arange(1,5)[:,None]*v%5)]=False
    idx=np.flatnonzero(eligible);K=125
    same=np.zeros(T,dtype=np.int64);any_=np.zeros(K,dtype=np.int64)
    for j in range(0,len(idx),512):
        y=digits(idx[j:j+512],7)
        z=encode((y[:,None,:]*np.array([1,3,2,4])[None,:,None]-v)%5)
        a=X[z[:,0]].cumsum(axis=1).max(axis=0);same=np.maximum(same,a)
        m=X[z,:K].reshape(len(z),4*K);m.sort(axis=1)
        any_=np.maximum(any_,m[:,-1:-K-1:-1].cumsum(axis=1).max(axis=0))
    assert claim['SAME']==same.tolist() and claim['ANY']==any_.tolist()
    for name,bounds in [('same_coset',same),('unrestricted_deletions',any_)]:
        limit=0
        for k,b in enumerate(bounds,1):
            if k*p<=(k-1)*int(b):break
            limit=k
        print('EXCHANGE_BOUND',name,'k',limit,'p',p,'B_k',bounds[limit-1],
              'next',bounds[limit] if limit<len(bounds) else 'not evaluated',flush=True)
        assert not (limit*p<=(limit-1)*int(bounds[limit-1]))
    # Falsify a reported maximum and require the same equality check to fail.
    false_claim=list(claim['ANY']);false_claim[0]-=1
    assert false_claim!=any_.tolist()

def main():
    sp.run(['g++','-O3','-march=native','-std=c++17','exchange.cpp','-o','exchange'],check=True,timeout=75)
    p=sp.run(['./exchange'],capture_output=True,text=True,timeout=220)
    print(p.stdout,p.stderr,flush=True);p.check_returncode()
    rows=[list(map(int,s.split())) for s in Path('parents.txt').read_text().splitlines()]
    parent=[];caps={}
    for line in p.stdout.splitlines():
        key,*xs=line.split()
        if key=='PARENT':parent.append(list(map(int,xs)))
        elif key in ('PRIVATE','ANY','SAME'):caps[key]=list(map(int,xs))
    assert len(rows)==len(parent)==82 and rows[0][0]==22882
    E=ball()
    for j,row in enumerate(rows):
        assert parent[j][0]==j
        verify_parent(row,parent[j],E)
    verify_caps(rows[0],E,caps)
    print('EXCHANGE_DONE',len(rows),'parents',round(time.monotonic()-start,2),flush=True)

if __name__=='__main__':main()
