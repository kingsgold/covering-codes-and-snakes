"""Regenerate the best two witnesses and their dual from short parameters.
Pure Python, independent of optimiser output. No files are written.
"""
from itertools import product
from pathlib import Path
def add(c,a,b):
    g,h='322032210','434421401'
    return ''.join(str((int(x)+a*int(y)+b*int(z))%5) for x,y,z in zip(c,g,h,strict=True))
def check():
    seeds='000000000 104203200 420024200 143420200 004121000 403431300 133201400 203140200 112313400'.split()
    orbit='313003000 204013030 412031440'.split()
    tails=['110002210 044423111 423344012 211133344 332212401 202014113 022341044',
           '024420141 201131410 140004240 014111212 332030323 402212411 403341012']
    core={add(c,a,b) for c in seeds for a,b in product(range(5),repeat=2)}
    base=core|{add(c,0,b) for c in orbit for b in range(5)}
    assert len(core)==225 and len(base)==240 and base==set(Path('logs/prefix240.txt').read_text().split())
    for alt,tail in zip(['','sat'],tails):
        path=Path('records')/alt/'covering-code-5-9-4-upper-247.yml'
        built=base|set(tail.split())
        assert len(built)==247 and ['    '+w for w in sorted(built)]==path.read_text().splitlines()[7:254]
    representatives='110001220 302214410 443322010 210304220 140032100 011420110 140300310 001341440'.split()
    dual=sorted((add(c,0,b),1+int(i in (2,7))) for i,c in enumerate(representatives) for b in range(5))
    assert Path('records/fixed240.tsv').read_text()==''.join(f'{w}\t{x}\n' for w,x in dual)
    print('OK core=225 prefix=240 witnesses=2 size=247 dual_support=40')
if __name__=='__main__':check()
