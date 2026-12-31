from pathlib import Path
f=Path('audit.py')
s=f.read_text()
s=s.replace("    assert 'error' in log and ('false' in log or 'failed' in log) and 'ok0' in log+text","    badline=text[:text.index('theorem ok0 :')].count('\\n')+1\n    assert f'Corrupt.lean:{badline}:' in log and 'error' in log and ('false' in log or 'failed' in log),log[:400]")
s=s.replace("    neg['remove_orbit'],_=check(folder,wc(C+[x for x in P if x not in [mix([payload(R/'parameters.json')['representatives'][0],payload(R/'parameters.json')['step']],[1,j]) for j in range(5)]]),False)","    params=payload(R/'parameters.json')\n    first={mix([params['representatives'][0],params['step']],[1,j]) for j in range(5)}\n    neg['remove_orbit'],_=check(folder,sorted(set(W)-first),False)")
s=s.replace("    assert len(C)*78117+len(H)==5**10","    assert len(C)*78117+len(H)==5**10\n    assert len([x for x in H if x.endswith('000')])==8\n    print('missing cosets', [x for x in H if x.endswith('000')], flush=True)")
f.write_text(s)
