"""Attach a persistent output stream to a self-contained, allowlisted cloud payload."""
from pathlib import Path
import ast, sys
base=Path(__file__).resolve().parent
job,tag=sys.argv[1:]
src=(base/'jobs'/(job+'.py')).read_text()
ast.parse(src)
script='''import os,sys,contextlib,traceback,time
from pathlib import Path
root=Path.cwd()
start_cloud=time.monotonic()
with (root/'result.txt').open('w',buffering=1) as output,contextlib.redirect_stdout(output),contextlib.redirect_stderr(output):
    try:
        exec(compile('''+repr(src)+''', 'payload.py', 'exec'),{'__name__':'__main__','__file__':str(root/'payload.py')})
    except Exception:
        traceback.print_exc()
        print('CLOUD_JOB_FAILED')
    else:
        print('CLOUD_JOB_OK')
    print('CLOUD_SECONDS',round(time.monotonic()-start_cloud,3))
'''
ast.parse(script)
out=base/'jobs'/('kg_'+tag+'.py')
assert not out.exists()
out.write_text(script)
print(out.name,job,len(script))
