"""Break the last translation orbit rather than insisting on an invariant patch."""
import subprocess as sp,time
import numpy as np
from mixed import facts,normal_rows,digits,emit

def run():
    sp.run(['g++','-O3','-std=c++17','-march=native','partial.cpp','-o','partial'],check=True,timeout=80)
    G,S,R,T,V,I,J=facts('q5d');N=5**7
    instances=[]
    for h in normal_rows(T):
        p=int(np.flatnonzero(h)[0]);j=1-p;axis=G[p];step=(G[j]-h[j]*G[p])%5
        f=T@h%5
        assert np.array_equal((f[:,None]*axis+T[:,j,None]*step)%5,T@G%5)
        block=5*(J//25)+f[J%25];slot=T[J%25,j]
        a=np.zeros((N,40),dtype=np.uint8)
        np.bitwise_or.at(a,(I,block),np.left_shift(1,slot).astype('u1'))
        # Cross-check the two coordinates of the complete residual decomposition.
        for b in (0,123,881,16341,N-1):
            e=digits(b,9);direct=(V!=e).sum(axis=2)<=R
            rebuilt=((a[b,5*np.arange(8)[:,None]+f]>>T[:,j])&1).astype(bool)
            assert np.array_equal(direct,rebuilt)
        instances.append((h,axis,step,a))
    for slack,seconds in [(1,25),(2,70),(3,55)]:
        for h,axis,step,a in instances:
            d=int(np.count_nonzero(step))
            # For a five-point line with d nonconstant positions a single
            # radius-R ball hits at most floor(d/(d-R)) points if d>R.
            if d>R and 3*(d//(d-R))<5:
                if slack==1:print('LINE_CAP',h.tolist(),d,'requires all five',flush=True)
                continue
            proc=sp.run(['./partial',str(slack),str(seconds)],input=a.tobytes(),capture_output=True,timeout=seconds+25,check=True)
            for line in proc.stdout.decode().splitlines():
                print('DIRECTION',h.tolist(),d,line,flush=True)
                if not line.startswith('ORBIT '):continue
                x,y=line[6:].split(' EXTRA');orbs=list(map(int,x.split()));tail=list(map(int,y.split()))
                patches=[(digits(k%N,9)+(k//N)*axis+t*step)%5 for k in orbs for t in range(5)]
                patches.extend((digits(k%N,9)+(k//N%5)*axis+(k//N//5)*step)%5 for k in tail)
                assert len(patches)<=23
                emit('q5d',G,S,np.zeros((0,9),dtype=int),T@G%5,np.array(patches),V,R)
                return

if __name__=='__main__':
    t0=time.monotonic();run();print('PARTIAL_DONE',round(time.monotonic()-t0,2),flush=True)
