"""Merge pre-audited, self-contained math payloads for a single private run.
Arguments: output-job first-payload [other-payloads ...]. Scripts run serially;
result files and subdirectories are separate even on a failed subproblem.
"""
from pathlib import Path
import ast,sys,base64,zlib
base=Path(__file__).resolve().parent/'jobs'
tag,*names=sys.argv[1:];assert names and len(names)==len(set(names))
assert all(x.replace('-','').isalnum() for x in [tag,*names])
bundles={}
for name in names:
    src=(base/f'{name}.py').read_text();ast.parse(src)
    bundles[name]=base64.b64encode(zlib.compress(src.encode(),9)).decode()
out=base/f'{tag}.py';assert not out.exists()
job=f'''import os,time,zlib,base64,traceback,contextlib
from pathlib import Path
cloudroot=Path.cwd()
failed=[]
for item,data in {bundles!r}.items():
    wd=cloudroot/item;wd.mkdir(exist_ok=False)
    os.chdir(wd);t0=time.monotonic()
    print('BATCH_BEGIN',item,flush=True)
    try:
        source=zlib.decompress(base64.b64decode(data))
        exec(compile(source,item+'.py','exec'),{{'__name__':'__main__','__file__':str(wd/(item+'.py'))}})
    except Exception:
        traceback.print_exc();failed.append(item)
    finally:
        os.chdir(cloudroot)
        print('BATCH_END',item,round(time.monotonic()-t0,2),flush=True)
if failed: raise RuntimeError('failed jobs '+str(failed))
print('BATCH_DONE',flush=True)
print('RUN_COMPLETE',flush=True)
'''
ast.parse(job);out.write_text(job)
print(out.name,names,len(job))
