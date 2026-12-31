from pathlib import Path
from emit import emit
import sys
def lift(line):
    fields=line.split()
    assert fields[0]=='FOUND' and len(fields[2:5])==3 and fields[5]=='+'
    i=int(fields[1])
    G=('322032210','434421401')
    A='000000000 104203200 420024200 143420200 004121000 403431300 133201400 203140200 112313400'.split()
    def tr(w,a,b):return ''.join(str((int(x)+a*int(y)+b*int(z))%5) for x,y,z in zip(w,*G))
    core=[tr(w,a,b) for w in A for a in range(5) for b in range(5)]
    def word(x,r=0):
        w=''.join(str(x//5**j%5) for j in range(7))+'00'
        a=x//5**7%5
        b=x//5**8+r
        if i==1:return tr(w,b,a)
        return tr(w,a-max(0,i-1)*b,b)
    patches=[word(int(x),r) for x in fields[2:5] for r in range(5)]
    extras=[word(int(x)) for x in fields[6:]]
    return core,patches,extras
if __name__=='__main__':
    line,=[a for a in Path(sys.argv[1]).read_text().splitlines() if a.startswith('FOUND ')]
    core,patches,extras=lift(line)
    print('orbits',patches[::5],'tail',extras)
    emit(core+patches+extras,9,4)
