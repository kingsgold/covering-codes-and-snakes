import ast,base64,zlib
from pathlib import Path
src=Path('../r07_pi/jobs/frontier-g.py')
def unpack(s):
    t=ast.parse(s)
    for e in ast.walk(t):
        if isinstance(e,ast.Dict):
            try: d=ast.literal_eval(e)
            except (ValueError,TypeError): continue
            if d and all(isinstance(v,str) and len(v)>80 for v in d.values()):return d
    raise ValueError('missing pack')
for job,v in unpack(src.read_bytes()).items():
    assert job in ('partial2','quaternary1')
    p=Path('frontier')/job
    p.mkdir(parents=True,exist_ok=True)
    source=zlib.decompress(base64.b64decode(v))
    (p/'entry.py').write_bytes(source)
    print(job,len(source))
    for name,blob in unpack(source).items():
        assert not Path(name).is_absolute() and ".." not in Path(name).parts
        (p/name).parent.mkdir(parents=True,exist_ok=True)
        raw=zlib.decompress(base64.b64decode(blob))
        (p/name).write_bytes(raw)
        print(name,len(raw))
