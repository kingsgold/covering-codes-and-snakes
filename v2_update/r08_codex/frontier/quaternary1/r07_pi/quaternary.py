"""Fixed-parent and small-exchange checks on the GF(4) pencil witnesses.
No field operation is ordinary addition modulo four. Symbols are pairs of bits.
"""
from pathlib import Path
import json,time
import numpy as np

Q=4**7;N=4**10
M=np.array([[0,0,0,0],[0,1,2,3],[0,2,3,1],[0,3,1,2]],dtype=np.int64)

def digits(x,n):return np.asarray(x,dtype=np.int64)[...,None]//4**np.arange(n)%4
def encode(a):return a@4**np.arange(a.shape[-1])
def words(x):return [''.join(map(str,row)) for row in digits(x,10)]

def walsh(a):
    v=np.asarray(a,dtype='i8').copy();n=1
    while n<N:
        y=v.reshape(-1,2,n);s=y[:,0].copy();y[:,0]+=y[:,1];y[:,1]=s-y[:,1];n*=2
    return v

def exchange(E,K,v,P,ball):
    # Two independent ways to count all translates of a private word set:
    # XOR convolution with exact integers, and direct sparse incidence.
    A=np.zeros(N,dtype='i8');A[P]=1
    F=walsh(walsh(A)*walsh(ball))
    assert not np.any(F%N);F//=N
    H=np.zeros(N,dtype='i4')
    for e in P:H[E^e]+=1
    p=len(P);assert np.array_equal(F,H) and H[0]==p and H.sum()==len(E)*p
    assert p>0
    y=np.arange(Q);tbl=H[y[:,None]^K];tbl.sort(axis=1)
    a=digits(y,7);mult=encode(M[1:,a])
    # All nonzero scalars are also the set of their inverses.
    zs=mult^v;other=~(zs==0).any(axis=0);assert other.sum()==Q-3
    cap1=tbl[zs[0,other],::-1].cumsum(axis=1).max(axis=0)
    allrows=tbl[zs[:,other].T].reshape(-1,192);allrows.sort(axis=1)
    cap=allrows[:,::-1].cumsum(axis=1).max(axis=0)
    for key,bounds in [('single',cap1),('arbitrary',cap)]:
        valid=0
        for k,b in enumerate(bounds,1):
            if k*p<=(k-1)*int(b):break
            valid=k
        assert valid>=1
        print('CAP4',key,'k',valid,'private',p,'bounds',*bounds[:valid+1],flush=True)

def emit(code,E):
    # Only reached if the baseline has no private word. Thin it while every
    # newly deleted ball is already covered by the other retained balls.
    cnt=np.zeros(N,dtype='i4')
    for x in code:cnt[E^x]+=1
    keep=[]
    for x in code:
        y=E^x
        if cnt[y].min()>1:cnt[y]-=1
        else:keep.append(x)
    assert cnt.min()>0 and len(keep)<192
    print('WITNESS',json.dumps(dict(tag='planes',G=[],seeds=words(keep),patch=[],size=len(keep))),flush=True)

def main():
    tt=time.monotonic();rows=np.loadtxt('frames4.txt',dtype=np.int64)
    assert rows.shape==(98,4)
    space=np.arange(N);weight=sum(((space>>(2*i))&3)!=0 for i in range(10))
    ball=weight<=4;E=np.flatnonzero(ball);assert len(E)==20686
    T=digits(np.arange(64),3);w=np.arange(Q);pairs=0;private=[]
    for j,(v,*g) in enumerate(rows):
        G=np.c_[digits(g,7),np.eye(3,dtype=int)]
        K=encode(np.bitwise_xor.reduce(M[T[:,:,None],G],axis=1))
        assert np.array_equal(K//Q,np.arange(64))
        a=encode(M[1:,digits(v,10)]);assert len(set(a))==3
        D=(a[:,None]^K).ravel();C=np.r_[K,D]
        assert len(set(C))==256 and len(set(D))==192
        sy=E^K[E//Q];cnt=np.bincount(sy,minlength=Q)
        old=sum(cnt[w^offset] for offset in a);assert old.min()>=1
        parent=old+cnt;x=int(parent.argmin());pair=C[weight[x^C]<=4]
        assert len(pair)==parent[x] and len(pair)>=2
        # Check physical distances independently of the two-bit popcount.
        direct=C[(digits(C,10)!=digits(x,10)).sum(axis=1)<=4]
        assert np.array_equal(direct,pair)
        P=E[old[sy^v]==1];private.append(len(P))
        if len(pair)==2:pairs+=1
        print('PARENT4',j,len(pair),*words([x,*pair]),'private',len(P))
        if not len(P):emit(D,E)
        elif j==0:
            assert (v,*g)==(6016,8805,9236,5440)
            exchange(E,K,v,P,ball)
    print('QUATERNARY_DONE',len(rows),'pairs',pairs,'private-range',min(private),max(private),'seconds',round(time.monotonic()-tt,2))

if __name__=='__main__':main()
