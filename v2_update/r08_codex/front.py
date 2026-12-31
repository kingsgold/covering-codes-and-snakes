"""Shard the actual r07 entrypoint on its (slack, direction) loop, preserving budgets."""
from pathlib import Path
import os,sys
root=Path(__file__).resolve().parent
d=root/'frontier'/'partial2'/'r07_pi'
sys.path.insert(0,str(d))
os.chdir(d)
s=(d/'partial.py').read_text()
assert s.count('for h,axis,step,a in instances:')==1
s=s.replace('for h,axis,step,a in instances:', '''for idx,(h,axis,step,a) in enumerate(instances):
            if slack!=int(sys.argv[1]) or idx!=int(sys.argv[2]):continue''')
s=s.replace('[(1,25),(2,70),(3,55)]','[(0,15),(1,25),(2,70),(3,55)]')
s=s.replace("if d>R and 3*", "if slack and d>R and 3*")
s=s.replace('import subprocess','import sys,subprocess')
s=s[:s.index('    sp.run(')] + s[s.index('    G,S,R,T'): ]
exec(compile(s,'partial.py','exec'))
