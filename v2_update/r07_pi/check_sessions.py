"""Read-only reconciliation of this track's Colab attempts across the round boundary."""
from pathlib import Path
from datetime import datetime, timezone
import json

root=Path(__file__).resolve().parent
snap=root/'logs'/'final.sessions'
end=snap.read_text()
prefixes=('cs06pi-','cs07pi-')
assert all(p not in end for p in prefixes)
for account in ('20108','0780','20118'):
    label='=== Colab Account: '+account+' ==='
    assert end.count(label)==1
    section=end.split(label)[1].split('=== Colab Account:')[0]
    assert 'No active sessions found' in section or 'Hardware:' in section
rows={}
for rd,prefix in zip(('r06_pi','r07_pi'),prefixes):
    for p in sorted((root.parent/rd/'logs').glob('*.log')):
        log=p.read_text();name=prefix+p.stem
        assert p.with_suffix('.before').is_file() and p.with_suffix('.all').is_file(),p
        after=p.with_suffix('.after').read_text()
        assert name not in after and ('Hardware:' in after or 'No active sessions found' in after),p
        if f'Session READY ({name})' in log:
            assert f"Stopping session '{name}'" in log and 'Session terminated.' in log,p
            rows[name]='released'
        elif 'Allocation refused' in log or '503 while allocating' in log:
            rows[name]='not allocated'
        else:
            raise RuntimeError('review ambiguous log: '+p.name)
summary=dict(cloud='Colab',prefixes=prefixes,sessions=rows,final_snapshot='logs/final.sessions',
             snapshot_utc=datetime.fromtimestamp(snap.stat().st_mtime,timezone.utc).isoformat(),
             own_active=0,other_tracks_excluded=True)
(root/'lead_audit').mkdir(exist_ok=True)
(root/'lead_audit'/'sessions.json').write_text(json.dumps(summary,indent=2)+'\n')
print('RELEASE CHECK',len(rows),'attempts,',list(rows.values()).count('released'),'released, own active=0')
