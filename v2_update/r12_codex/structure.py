from collections import Counter
from pathlib import Path
for n,source in [(14,'r07_pi/gains/q5a'),(13,'r06_pi')]:
    root=Path('..')/source/'records'
    s=''.join(next(root.glob(f'snake-in-the-box-{n}-lower-*.txt')).read_text().split())
    v=[0]
    for x in s:v.append(v[-1]^(1<<int(x,16)))
    pos={x:i for i,x in enumerate(v)}
    nbr=[[pos[y^(1<<c)] for c in range(n) if y^(1<<c) in pos] for y in range(1<<n)]
    print(n,len(s),'upper',[(i,c) for i,c in enumerate(s) if int(c,16)>=10])
    print('counts',sorted(Counter(len(a) for y,a in enumerate(nbr) if y not in pos).items()))
    print('endpoints',[(i,sorted((len(nbr[x^(1<<c)]),c) for c in range(n) if x^(1<<c) not in pos)) for i,x in [(0,v[0]),(len(s),v[-1])]])
    for limit in [30,80,160,300]:
        cuts=[0,len(v)-1]+[i for i,c in enumerate(s) if int(c,16)>=n-2]
        indexes={j for i in cuts for j in range(max(0,i-limit),min(len(v),i+limit+1))}
        avail=[x for x in range(1<<n) if x not in pos and all(j in indexes for j in nbr[x])]
        print(limit,len(indexes),len(avail),Counter(len(nbr[x]) for x in avail))
    for k in range(1,5):
        print('hot',k,Counter(min(min(i,len(v)-1-i) for i in a)//100 for y,a in enumerate(nbr) if y not in pos and len(a)==k).most_common(5))
