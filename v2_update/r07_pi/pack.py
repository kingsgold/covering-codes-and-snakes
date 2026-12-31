"""Bundle only explicit public inputs. A cold VM receives no search code."""
from pathlib import Path
import ast,base64,os,sys,zlib
base=Path(__file__).resolve().parent
root=base.parent
old=root/'r06_pi'
job,tag=sys.argv[1:3]
files={};limit=700

def add(dst,source):
    content=source.read_text()
    if source.suffix=='.py':ast.parse(content)
    files[dst]=base64.b64encode(zlib.compress(content.encode(),9)).decode()

def own(*names):
    for name in names:add('r07_pi/'+name,base/name)
if job=='ports':
    own('ports.py','ports.cpp');limit=3980
    for n,l in [(13,2952),(14,5866)]:
        add(f'r07_pi/q{n}.txt',old/'records'/f'snake-in-the-box-{n}-lower-{l}.txt')
    add('r07_pi/c13.txt',root/'r01/baselines/certs/coil-in-the-box-13-lower-2932.txt')
elif job=='windows':
    own('windows.py','verify_windows.py');limit=520
    for key,dst in [('snake-in-the-box-13-lower-2952','q13'),('coil-in-the-box-13-lower-2932','c13')]:
        add('r07_pi/'+dst+'.txt',base/'records'/(key+'.txt'))
elif job=='pencils':
    own('pencils.cpp','pencils.py','quotient.cpp');limit=2600
elif job=='quaternary':
    own('quaternary.py');limit=260
    add('r07_pi/frames4.txt',base/'inputs'/'frames4.txt')
elif job=='exchange':
    own('exchange.cpp','exchange.py');limit=900
    add('r07_pi/parents.txt',base/'inputs'/'parents.txt')
elif job=='frames':
    own('frames.cpp','frames.py','profiles.py');limit=1300
elif job=='planes':
    own('planes.cpp','planes.py');limit=2650
elif job=='isometries':
    own('isometries.cpp','isometries.py','profiles.py');limit=760
elif job=='partial':
    own('partial.cpp','partial.py','mixed.py','profiles.py');limit=1040
elif job=='residue':
    own('residue.py','residue.cpp','mixed.py','profiles.py');limit=3200
elif job=='audit':
    own('audit.py','parity.py');limit=1100
    for key in ['verify.py','tools/verify_cpp.cpp','tools/triple_verify_cov.py']:
        add(key,root/key)
    sub=(base/os.getenv('CERT_SUBDIR','records')).resolve()
    assert base in sub.parents and sub.name=='records'
    for p in sorted(sub.iterdir()):
        if p.suffix in ('.txt','.yml') and p.name.startswith(('snake-in-the-box-','coil-in-the-box-','covering-code-')):add('r07_pi/records/'+p.name,p)
    assert any(key.endswith('.yml') for key in files)
else: raise ValueError(job)
out=base/'jobs'/f'{tag}.py';assert not out.exists()
source=f'''import os,subprocess,sys,zlib,base64
from pathlib import Path
for filename,data in {files!r}.items():
    p=Path(filename);p.parent.mkdir(exist_ok=True,parents=True)
    p.write_bytes(zlib.decompress(base64.b64decode(data)))
os.chdir('r07_pi')
os.environ.update(OMP_NUM_THREADS='1',OPENBLAS_NUM_THREADS='1',MKL_NUM_THREADS='1')
p=subprocess.run([sys.executable,'-u','-B','{job}.py'],capture_output=True,text=True,timeout={limit})
for line in p.stdout.splitlines()+p.stderr.splitlines():print(line,flush=True)
p.check_returncode()
assert '{job.upper()}_DONE' in p.stdout
print('RUN_COMPLETE',flush=True)
'''
ast.parse(source);out.write_text(source)
print(out.name,list(files))
