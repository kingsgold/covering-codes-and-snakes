import sys
sys.path.insert(0,'frontier/partial2/r07_pi')
from mixed import facts,normal_rows,digits
import numpy as np
G,S,R,T,V,I,J=facts('q5d')
for i,h in enumerate(normal_rows(T)):
    p=int(np.flatnonzero(h)[0]);j=1-p
    B=5*(J//25)+(T@h)[J%25]%5
    a=np.zeros((5**7,40),dtype=np.uint8)
    np.bitwise_or.at(a,(I,B),np.left_shift(1,T[J%25,j]).astype('u1'))
    a.tofile(f'scratch/inc{i}')
