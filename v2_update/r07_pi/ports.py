"""One private CPU job covering all three families, with an early regression gate."""
from pathlib import Path
import subprocess as sp
import time

t0=time.monotonic()
sp.run(['g++','-std=c++17','-O3','-march=native','-Wall','ports.cpp','-o','ports'],timeout=80,check=True)
# A zero-second probe exercises input, closing-edge and mandatory recovery
# checks in every dimension before a long search is allowed.
cases=[(13,'q13.txt','snake',2952),(14,'q14.txt','snake',5866),(13,'c13.txt','coil',2932)]
for n,f,kind,lb in cases:
    report=sp.run(['./ports',str(n),f,'0','488',kind],text=True,capture_output=True,timeout=15,check=True).stdout
    assert 'PORT_RECOVERY' in report and f' {n} {lb} TS=' in report
    print('regression',kind,n,lb,flush=True)
for j,(n,f,kind,lb) in enumerate(cases):
    print('BEGIN_PORTS',kind,n,flush=True)
    sp.run(['./ports',str(n),f,'1200',str(62401+j),kind],timeout=1280,check=True)
print('PORTS_DONE',time.monotonic()-t0,flush=True)
