"""Reassemble the returned cold report only for the exact files packed for that VM."""
import ast, base64, json, sys, zlib, os
from pathlib import Path

if not __debug__:raise RuntimeError('audit collection requires assertions')
base=Path(__file__).resolve().parent
certs=(base/os.getenv('CERT_SUBDIR','records')).resolve()
assert base in certs.parents and certs.name=='records'
dest=certs.parent
name=sys.argv[1]
pack=sys.argv[2] if len(sys.argv)>2 else name
remote=base/'kaggle'/name/'out'/'result.txt'
bundle=sys.argv[3] if len(sys.argv)>3 else pack
payload_source=(base/'jobs'/f'{pack}.py').read_text()
batch_source=(base/'jobs'/f'{bundle}.py').read_text()
if bundle!=pack:
    packed,=[n.iter.func.value for n in ast.parse(batch_source).body if isinstance(n,ast.For) and isinstance(n.iter,ast.Call) and isinstance(n.iter.func,ast.Attribute) and n.iter.func.attr=='items']
    assert zlib.decompress(base64.b64decode(ast.literal_eval(packed)[pack])).decode()==payload_source
if remote.is_file():
    source=remote
    script=(base/'jobs'/f'kg_{name}.py').read_text()
    assert repr(batch_source) in script
    marker='CLOUD_JOB_OK'
else:
    source=base/'logs'/f'{name}.log'
    marker='Session terminated.'
log=source.read_text()
if bundle!=pack:
    # An unrelated second subjob can fail. Only accept a finished, returned
    # kernel and the complete, unambiguous audit section, never its neighbours.
    assert (marker in log or (source==remote and 'CLOUD_SECONDS ' in log))
    assert log.count('BATCH_BEGIN '+pack+'\n')==log.count('BATCH_END '+pack+' ')==1
    log=log.split('BATCH_BEGIN '+pack+'\n')[1].split('BATCH_END '+pack+' ')[0]
else:assert marker in log
assert 'RUN_COMPLETE' in log and 'AUDIT_DONE' in log and 'Traceback' not in log
row,=[line[len('AUDIT_JSON '):] for line in log.splitlines() if line.startswith('AUDIT_JSON ')]
audit=json.loads(row)
assert audit['all_passed'] and len(audit['destructive_controls'])>=3
payload,=[n.iter.func.value for n in ast.parse(payload_source).body if isinstance(n,ast.For) and isinstance(n.iter,ast.Call) and isinstance(n.iter.func,ast.Attribute) and n.iter.func.attr=='items']
files=ast.literal_eval(payload)
for src,b64 in files.items():
    source_file=certs/Path(src).name if src.startswith('r07_pi/records/') else base.parent/src
    assert source_file.read_bytes()==zlib.decompress(base64.b64decode(b64)),src
assert {i['file'] for i in audit['positive']}=={str(p.relative_to(dest)) for p in certs.glob('*.yml')}
audit.update(cold_job='jobs/'+pack+'.py',bundle='jobs/'+bundle+'.py',cold_log=str(source.relative_to(base)),inputs_match_on_disk=True)
if source==remote:
    audit['cloud']='Kaggle private; internet disabled'
    audit['slug']=(remote.parent.parent/'slug.txt').read_text().strip()
out=dest/'lead_audit'/'audit_r07_pi.json'
report=json.dumps(audit,indent=2)+'\n'
if out.exists():
    if out.read_bytes()!=report.encode():
        raise FileExistsError('sealed audit differs; use a new CERT_SUBDIR')
    print(out.relative_to(base),'identical; no files rewritten')
    sys.exit(0)
# Serialise the same deterministic text as the remote proof generator.
# No proof search, satisfiability checking or Lean execution on this host.
if 'parity' in audit:
    folder=dest/'parity';folder.mkdir(exist_ok=True)
    for f in sorted(certs.glob('snake*.txt')):
        length=int(f.stem.rsplit('-',1)[1])
        assert f'PARITY {f.name} positive=2 RAT=2 RUP=5 corrupt=rejected' in audit['parity']
        s=length+3;v=s+1;file=folder/(f.stem+'-fixed-plus-one')
        with file.with_suffix('.cnf').open('w') as out_cnf:
            print('p cnf',s,4*(length+2),file=out_cnf)
            def edge(a,b):
                for sign in (1,-1):
                    for guard in (s,-s):print(guard,sign*a,sign*b,0,file=out_cnf)
            for i in range(1,length+2):edge(i,i+1)
            edge(1,(length+2)*(1 if length%2 else -1))
        file.with_suffix('.drat').write_text(f'{v} -1 0\n-{v} 1 0\n{s} {v} 0\n{s} -{v} 0\n{s} 0\n{v} 0\n0\n')
out.parent.mkdir(exist_ok=True)
with out.open('x') as f:f.write(report)
out.chmod(0o444)
print(out.name,'positive',len(audit['positive']),'negative',len(audit['destructive_controls']),'all_passed',audit['all_passed'])
