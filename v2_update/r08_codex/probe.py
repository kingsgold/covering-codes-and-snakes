import sys
sys.path.insert(0,'frontier/partial2/r07_pi')
from mixed import *
for tag in ['q5d','q5c']:
    G,S,R,T,V,I,J=facts(tag)
    for h in normal_rows(T):
        x=h@G%5; d=int(np.count_nonzero(x))
        if tag=='q5c' and d>6 and list(h)!=[1,1,0]: continue
        print(tag,h,x,d,'cost',(5+(d//(d-R))-1)//(d//(d-R)) if d>R else 1)
