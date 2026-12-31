"""CPU-only alternative to a GPU triplet scan; every accepted code is explicit."""
import json,subprocess,time
start=time.monotonic()
subprocess.run(['g++','-std=c++17','-O3','-march=native','planes.cpp','-o','planes'],timeout=80,check=True)
res=subprocess.run(['./planes','2400','1079514'],text=True,capture_output=True,timeout=2490)
for line in res.stdout.splitlines():
    print(line,flush=True)
    if line.startswith('QUAT '):
        S=[''.join(str((x>>(2*j))&3) for j in range(10)) for x in map(int,line.split()[1:])]
        assert len(set(S))==len(S) and 192<=len(S)<208
        print('WITNESS',json.dumps(dict(tag='planes',G=[],seeds=S,patch=[],size=len(S))),flush=True)
print(res.stderr,flush=True)
res.check_returncode()
assert res.stdout.count('RECOVERY holes=')==3
print('PLANES_DONE',time.monotonic()-start)
