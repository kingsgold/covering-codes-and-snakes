"""Replay fixed-window case trees from scratch, with set graphs and explicit frozen words."""
from pathlib import Path
import json
from collections import Counter,deque


def require(ok,msg):
    if not ok:raise ValueError(msg)

def input_graph(ts,cycle,n):
    v=[];on=set()
    for letter in ts:
        v.append(sum(2**j for j in on));j=int(letter,36)
        require(0<=j<n,'symbol');on.symmetric_difference_update({j})
    if cycle:require(not on,'cycle not closed')
    else:v.append(sum(2**j for j in on))
    require(len(v)==len(set(v)),'duplicate')
    where={x:i for i,x in enumerate(v)}
    neighbours=[{x^(1<<j) for j in range(n)} for x in range(2**n)]
    for x,i in where.items():
        expected={v[(i+d)%len(v)] for d in (-1,1) if cycle or 0<=i+d<len(v)}
        require(neighbours[x]&where.keys()==expected,'chord')
    return v,neighbours


def replay(tree,universe,s,t,length,edges):
    ptr=0
    def check(U,a,b,k):
        nonlocal ptr
        require(a in U and b in U and a!=b,'endpoints')
        require(ptr<len(tree),'missing branch');token=tree[ptr];ptr+=1
        if token=='A':require(b in edges[a] and k>1,'false adjacency leaf');return
        require(b not in edges[a],'endpoints touch')
        # Strip leaves in parallel, then intersect with the rooted component.
        while True:
            drop={x for x in U-{a,b} if len(edges[x]&U)<2}
            if not drop:break
            U=U-drop
        q=deque([a]);C={a}
        while q:
            for x in edges[q.popleft()].intersection(U).difference(C):
                C.add(x);q.append(x)
        if token=='X':require(b not in C,'false disconnection leaf');return
        require(b in C,'unexpected disconnection')
        if token=='P':
            # Count alternating colours explicitly, reserving one adjacent
            # position per endpoint even if they could share one neighbour.
            need=Counter((a.bit_count()+j)%2 for j in range(k+1))
            near=(edges[a]|edges[b])&C
            capacity=Counter(x.bit_count()%2 for x in C-near)
            quota=Counter(1-x.bit_count()%2 for x in (a,b))
            capacity+=quota&Counter(x.bit_count()%2 for x in near)
            require(any(need[p]>capacity[p] for p in (0,1)),'false capacity leaf');return
        require(token in ('L','R'),'unknown token')
        x=a if token=='L' else b;adj=edges[x]&C
        require(adj,'empty split')
        for y in sorted(adj):
            smaller=(C-{x}-adj)|{y}
            if x==a:check(smaller,y,b,k-1)
            else:check(smaller,a,y,k-1)
    check(universe,s,t,length)
    require(ptr==len(tree),'trailing branch')


def verify(data,ts,kind):
    cycle=kind=='coil';require(data['kind']==kind and data['dim']==13 and data['length']==len(ts),'identity')
    v,graph=input_graph(ts,cycle,13);n=len(v)
    w=data['width'];step=data['stride'];limit=w-step+1
    require(0<step<=w and w<n-3,'window size')
    anchors=list(range(0,n if cycle else n-w,step))
    if not cycle and anchors[-1]+w<n-1:anchors.append(n-w-1)
    require(len(anchors)==len(data['trees']),'missing window')
    covered=set()
    for i,tree in zip(anchors,data['trees']):
        a=v[i];b=v[(i+w)%n]
        interior={v[(i+j)%n] for j in range(1,w)}
        frozen=set(v)-interior-{a,b}
        forbidden=set(frozen)
        for x in frozen:forbidden.update(graph[x])
        allowed=(set(range(len(graph)))-forbidden)|{a,b}
        replay(tree,allowed,a,b,w+2,graph)
        covered.update((i+j)%n for j in range(w-limit+1))
    require(set(range(n if cycle else n-limit))<=covered,'interval gap')
    return limit


def main():
    paths=sorted(Path('proofs').glob('*.json'));kinds=set()
    for file in paths:
        kind=file.stem.split('-')[0];require(kind in ('snake','coil'),'kind')
        data=json.loads(file.read_text());ts=''.join(Path('q13.txt' if kind=='snake' else 'c13.txt').read_text().split())
        limit=verify(data,ts,kind);kinds.add(kind)
        tests=[dict(data,trees=data['trees'][:-1]),dict(data,trees=['?']+data['trees'][1:]),dict(data,length=data['length']+1)]
        for bad,reason in zip(tests,('missing window','unknown token','identity')):
            try:verify(bad,ts,kind)
            except ValueError as e:require(str(e)==reason,'unexpected rejection: '+str(e))
            else:raise ValueError('corrupted certificate accepted')
        print('WINDOW_CHECK',file.name,'starts',len(data['trees']),'limit',limit,'rejected=3',flush=True)
    print('WINDOW_REPLAY',sorted(kinds),'certificates',len(paths),flush=True)

if __name__=='__main__':main()
