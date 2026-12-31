"""Fixed-endpoint interval obstructions; emit compact case trees, not SAT claims."""
from pathlib import Path
from collections import Counter
import itertools as it
import json, subprocess as sp, sys, time

start=time.monotonic()

def positions(ts):
    v=[0]
    for c in ts:v.append(v[-1]^(1<<int(c,16)))
    return v

def symbols(v):
    assert all((x^y).bit_count()==1 for x,y in zip(v,v[1:]))
    return ''.join(format((x^y).bit_length()-1,'x') for x,y in zip(v,v[1:]))

def bits(x):
    while x:
        b=x&-x;yield b.bit_length()-1;x-=b

class Limit(Exception):pass

class Instance:
    def __init__(self,v,n):
        self.n=n;self.old=set(v);assert len(v)==len(self.old)
        self.cnt=Counter(x^(1<<i) for x in v for i in range(n))
        self.free=set(range(1<<n))-self.cnt.keys()-self.old

    def interval(self,arc,budget,deadline):
        # The only old vertices allowed to touch the replacement interior
        # are endpoints and vertices about to be removed. Count all such hits.
        local=Counter(x^(1<<i) for x in arc for i in range(self.n))
        pool=sorted(set(arc)|self.free|{x for x in local if x not in self.old and local[x]==self.cnt[x]})
        index={x:i for i,x in enumerate(pool)}
        adj=[sum(1<<index[u] for i in range(self.n) if (u:=x^(1<<i)) in index) for x in pool]
        odd=sum(1<<i for i,x in enumerate(pool) if x.bit_count()%2)
        tree=[]
        def visit(active,a,b,need):
            if len(tree)>=budget or (len(tree)%512==0 and time.monotonic()>=deadline):raise Limit
            if (adj[a]>>b)&1:
                if need<=1:return [pool[a],pool[b]]
                tree.append('A');return
            # Connected component of the current left endpoint.
            front=1<<a;seen=front
            while front:
                near=0
                for x in bits(front):near|=adj[x]
                front=near&active&~seen;seen|=front
            if not (seen>>b)&1:tree.append('X');return
            # Every internal vertex requires two neighbours in the live graph.
            ends=(1<<a)|(1<<b);todo=seen&~ends
            while todo:
                low=todo&-todo;todo-=low;x=low.bit_length()-1
                if (adj[x]&seen).bit_count()<2:
                    seen^=low;todo|=adj[x]&seen&~ends
            # At most one live neighbour of each endpoint can be used. Treat
            # intersections as a union, so no forbidden vertex is double charged.
            near=adj[a]|adj[b];same=odd if odd&(1<<a) else ~odd
            for colour,required in ((same,need//2+1),(~same,(need+1)//2)):
                count=(seen&colour&~near).bit_count()
                count+=min((seen&colour&near).bit_count(),(ends&~colour).bit_count())
                if count<required:tree.append('P');return
            left=(seen&adj[a]).bit_count()<=(seen&adj[b]).bit_count()
            x=a if left else b;tree.append('L' if left else 'R')
            for y in bits(seen&adj[x]):
                sub=(seen&~((1<<x)|adj[x]))|(1<<y)
                route=visit(sub,y if left else a,b if left else y,need-1)
                if route:return [pool[a]]+route if left else route+[pool[b]]
        route=visit((1<<len(pool))-1,index[arc[0]],index[arc[-1]],len(arc)+1)
        return ''.join(tree),route

def solve(kind,seed):
    cyc=kind=='coil';v=positions(seed)
    if cyc:assert v.pop()==v[0]
    obj=Instance(v,13);deadline=time.monotonic()+85
    for width,stride in [(32,8),(64,16),(96,16),(128,16)]:
        N=len(v);last=N-1-width
        starts=list(range(0,N if cyc else last+1,stride))
        if not cyc and starts[-1]!=last:starts.append(last)
        proof=[];nodes=0
        for i in starts:
            z=v[i:]+v[:i] if cyc else v
            a=0 if cyc else i
            try:tree,route=obj.interval(z[a:a+width+1],120000-nodes,deadline)
            except Limit:
                print('WINDOW_LIMIT',kind,width,'done',len(proof),'nodes',nodes,flush=True);return
            if route:
                new=z[:a]+route+z[a+width+1:]
                if cyc:new.append(new[0])
                ts=symbols(new);assert len(ts)>=len(seed)+2
                print('COIL' if cyc else 'PATH',13,len(ts),'TS='+ts,flush=True);return
            nodes+=len(tree);proof.append(tree)
        data=dict(kind=kind,dim=13,length=len(seed),width=width,stride=stride,trees=proof)
        file=Path('proofs')/f'{kind}-13-{width}.json'
        file.write_text(json.dumps(data,separators=(',',':'))+'\n')
        print('WINDOW_CERT',file.name,'starts',len(proof),'nodes',nodes,'guaranteed',width-stride+1,flush=True)

def main():
    Path('proofs').mkdir(exist_ok=True)
    # A length-three geodesic must be replaceable, while the known Q4
    # length-seven snake must not admit another two edges.
    for label,seq,should in [('short','023',True),('long','0120310',False)]:
        v=positions(seq);tree,route=Instance(v,4).interval(v,100000,time.monotonic()+5)
        assert bool(route)==should
        if route:assert len(route)>=len(v)+2
        print('TOY',label,'witness' if route else 'cut',len(tree))
    for kind,name in [('snake','q13.txt'),('coil','c13.txt')]:
        solve(kind,''.join(Path(name).read_text().split()))
    # New interpreter: checker does not import the solver or use its graph.
    sp.run([sys.executable,'-B','-u','verify_windows.py'],timeout=270,check=True)
    print('WINDOWS_DONE',round(time.monotonic()-start,2))

if __name__=='__main__':main()
