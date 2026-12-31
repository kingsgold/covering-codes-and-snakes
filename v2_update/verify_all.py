"""Replay the finite certificates. No search, network access or package manager."""
import itertools as it
import json
import math
import os
from pathlib import Path
import re
import subprocess as sp
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
DATA = ROOT / 'certificates'
STEP = '1232322101'
if not __debug__:
    raise RuntimeError('enable assertions')


def check(ok, why):
    if not ok:
        raise ValueError(why)


def distinct(rows):
    obj = dict(rows)
    check(len(obj) == len(rows), 'duplicate key')
    return obj


def event(test, **data):
    print(json.dumps(dict(test=test, **data), sort_keys=True), flush=True)


def run(args, data=None, rc=0, wd=None, limit=240):
    p = sp.run(args, input=data, text=True, stdout=sp.PIPE, stderr=sp.STDOUT,
               cwd=wd, timeout=limit)
    if p.returncode != rc:
        raise RuntimeError((Path(args[0]).name, p.returncode, p.stdout[-1200:]))
    return p.stdout


def words(name, q, n, size):
    rows = (DATA / name).read_text().splitlines()
    check(len(rows) == len(set(rows)) == size, name + ': multiplicity')
    check(all(re.fullmatch(f'[0-{q-1}]{{{n}}}', w) for w in rows), name + ': alphabet')
    return rows


def combine(rows, coefficients):
    return ''.join(str(sum(int(a)*b for a,b in zip(col, coefficients, strict=True)) % 5)
                   for col in zip(*rows, strict=True))


def coset(seed, rows):
    return [combine([seed, *rows], (1, *c)) for c in it.product(range(5), repeat=len(rows))]


def dist(x, y):
    return sum(a != b for a,b in zip(x, y, strict=True))


def volume(q, n, r):
    return sum(math.comb(n, j)*(q-1)**j for j in range(r+1))


def cover(folder, test, q, n, r, code, expected_holes=0):
    # Both executables return 2 for a genuine uncovered word, 3 for bad input.
    rc = 2 if expected_holes else 0
    raw = f'{q} {n} {r} {len(code)}\n' + '\n'.join(code) + '\n'
    header, *holes = run([folder/'distance'], raw, rc).splitlines()
    hist = list(map(int, header.split()))
    *shell, mass = map(int, run([folder/'balls_full'], raw, rc).split())
    check(hist == shell and len(hist) == r+2 and sum(hist) == q**n, 'histogram')
    check(mass == volume(q,n,r)*len(code) and hist[0] == len(code), 'ball count')
    check((hist[-1] > 0 if expected_holes == -1 else hist[-1] == expected_holes), test)
    check(hist[-1] or hist[r], 'radius smaller than reported')
    if hist[-1] <= 1000:
        check(len(set(holes)) == len(holes) == hist[-1], 'missing hole list')
    event(test, q=q, n=n, R=r, size=len(code), distances=hist[:-1],
          uncovered=hist[-1], space=q**n, engine_rc=[rc,rc])
    return hist, set(holes)


def quaternary():
    mul = ((0,0,0,0), (0,1,2,3), (0,2,3,1), (0,3,1,2))
    g = ('1121202100', '0110012010', '0001111001', '0002311000')
    rows = words('q4-10.txt',4,10,192)
    made = set()
    for a,b,c in it.product(range(4), repeat=3):
        for t in range(1,4):
            made.add(''.join(str(mul[a][int(x)] ^ mul[b][int(y)] ^ mul[c][int(z)] ^ mul[t][int(w)])
                             for x,y,z,w in zip(*g, strict=True)))
    check(made == set(rows), 'four-symbol construction')
    return rows


def eleven():
    rows = words('q5-11.txt',5,11,8)
    check(rows == ['10030141111','01030224132','00120214310','00001402323',
                   '00010143122','00020231244','00030324311','00040412433'], 'pencil')
    check([combine([rows[4]], (i,)) for i in range(1,5)] == rows[4:], 'multiples')
    full = sum([coset(x, rows[:4]) for x in rows[4:]], [])
    check(len(full) == len(set(full)) == 2500, 'four distinct cosets')
    return full


def nine(folder):
    a,b = [words('q5-9'+t+'.txt',5,9,247) for t in 'ab']
    generators = ['322032210','434421401']
    seeds = '000000000 104203200 420024200 143420200 004121000 403431300 133201400 203140200 112313400'.split()
    extra = '313003000 204013030 412031440'.split()
    base = sum([coset(x,generators) for x in seeds], [])
    base += sum([coset(x,generators[1:]) for x in extra], [])
    check(len(base) == len(set(base)) == 240 and set(base) <= set(a) & set(b), 'prefix 240')
    for tag,code,d2 in [('a',a,140725), ('b',b,140798)]:
        hist,_ = cover(folder,'q5-9'+tag,5,9,4,code)
        check(hist[2] == d2, 'distance-two invariant')
    _,holes = cover(folder,'prefix240',5,9,4,base,40)
    pairs = [s.split() for s in (DATA/'fixed240.tsv').read_text().splitlines()]
    w = distinct([(x,int(v)) for x,v in pairs])
    check(set(w) == holes and sum(w.values()) == 50 and min(w.values())>0, 'weights at 240')
    data = '5 9 4 40 8\n' + ''.join(f'{x} {v}\n' for x,v in w.items())
    peak, howmany = map(int,run([folder/'balls_full','dual'], data).split())
    check((peak, math.ceil(50/peak)) == (8,7) and howmany>0, 'nine-letter cap')
    event('dual240', total=50, bound=peak, minimum=7, maximizers=howmany)
    return a,b


def score(folder, tables):
    rows = sorted(set().union(*tables))
    s = f'{len(rows)} {len(tables)}\n'
    s += ''.join(x+' '+' '.join(str(w.get(x,0)) for w in tables)+'\n' for x in rows)
    left,right = [run([folder/t],s) for t in ('score','balls')]
    check(left == right, 'weight scans differ')
    n,*out = left.splitlines()
    check(int(n)==5**10 and len(out)==len(tables), 'weight scan size')
    return [tuple(map(int,row.split())) for row in out]


def ten(folder):
    duals = json.loads((DATA/'duals.json').read_text(),object_pairs_hook=distinct)
    reps = duals['reps']
    check(reps == '0114110000 3023010120 0343023410 1021133240 3003002030 4342210210'.split(), 'orbit labels')
    generators = ['1231211100','1110014010','0001111001']
    core = sorted(coset('0'*10,generators))
    check(STEP == combine(generators,(1,0,1)) and STEP in core, 'step')
    def line(w): return coset(w,[STEP])
    groups = list(map(line,reps))
    patch = sorted(sum(groups,[]))
    code = words('q5-10.txt',5,10,155)
    check(sorted(core+patch)==sorted(code), 'ten-letter construction')
    cover(folder,'q5-10',5,10,5,code)
    _,holes = cover(folder,'core125',5,10,5,core,1000)
    check({y for x in holes if x[0]=='0' for y in line(x)}==holes, 'residual lines')
    owners = {x:{i for i,g in enumerate(groups) if any(dist(c,x)<=5 for c in g)} for x in holes}
    check(all(owners.values()), 'incomplete repair')
    tables, cases = [], {}
    for case in duals['cases']:
        drop = tuple(case['drop'])
        check(1<=len(drop)<=3 and drop==tuple(sorted(set(drop))) and set(drop)<=set(range(6)) and drop not in cases, 'drop set')
        live = {x for x in holes if owners[x] <= set(drop)}
        weights = {}
        for x,v in case['lines'].items():
            check(type(v) is int and 0<v<1000000 and re.fullmatch('[0-4]{10}',x), 'weight')
            for y in line(x):
                check(y in live and y not in weights, 'support')
                weights[y] = v
        check(sum(weights.values())==case['total'], 'weight sum')
        cost = 5*len(drop)
        check((cost-1)*case['cap'] < case['total'] <= cost*case['cap'], 'dual gap')
        tables.append(weights)
        cases[drop] = dict(total=case['total'], cap=case['cap'], holes=len(live), minimum=cost)
    required = {id_ for size in (1,2) for id_ in it.combinations(range(6),size)}
    required |= {tuple(map(int,t)) for t in '023 024 034 035 234 235 345'.split()}
    check(set(cases)==required, '28 cases')
    bad = tables[0].copy()
    for x in line(next(iter(bad))): bad[x]+=duals['cases'][0]['cap']
    results = score(folder,tables+[bad])
    for (drop,c),(cap,mult,mass) in zip(cases.items(),results[:-1],strict=True):
        check(cap == c['cap'] and mult>0 and mass==volume(5,10,5)*c['total'], 'capacity')
        event('dual'+''.join(map(str,drop)), **c)
    check(results[-1][0] > duals['cases'][0]['cap'], 'mutated weights accepted')
    event('negative-weight', peak=results[-1][0], rejected=True)
    event('families', cases=len(cases), partial_deletions=sum(31**len(d) for d in cases))
    return code, core, patch, holes


def path(ts):
    check(ts and set(ts) <= set('0123456789abcd'), 'coordinate')
    vertices=[0]
    for c in ts: vertices.append(vertices[-1]^(1<<int(c,16)))
    positions = {x:i for i,x in enumerate(vertices)}
    check(len(positions)==len(vertices), 'repeated vertex')
    for i,x in enumerate(vertices):
        for j in range(14):
            k=positions.get(x^(1<<j))
            check(k is None or abs(i-k)==1, 'chord')
    # Rebuild vertices from coordinate parities and compare every pair.
    bits = [0]*14
    points = [0]
    for c in ts:
        bits[int(c,16)] ^= 1
        points.append(int(''.join(map(str,bits)),2))
    for j,v in enumerate(points):
        if j: check((v^points[j-1]).bit_count()==1,'missing edge')
        for i in range(j-1): check((v^points[i]).bit_count()>=2,'nonedge distance')
    return len(points)


def bind_lean(core,patch,holes):
    src=(ROOT/'Certificates.lean').read_text()
    def rows(block): return [''.join(x.split(', ')) for x in re.findall('⟨([0-4](?:, [0-4]){9})⟩',block)]
    check(rows(src.split('def part0')[0])==core,'Lean core mismatch')
    parts=re.findall(r'def part(\d+) : Word × List Word := (.*?)\n\ntheorem ok',src,re.S)
    check(len(parts)==len(patch)==30, 'Lean parts')
    residual=[]
    for j,(idx,block) in enumerate(parts):
        c,*xs=rows(block)
        check(int(idx)==j and c==patch[j] and xs and all(dist(c,x)<=5 for x in xs),'Lean assignment')
        residual.extend(xs)
    check(sorted(residual)==sorted(holes), 'Lean residual list')
    check('  ['+', '.join('part'+str(i) for i in range(30))+']' in src, 'Lean table')
    return src


def proof(folder,src):
    version=run(['lean','--version'])
    check('version 4.36.0,' in version, 'Lean 4.36.0 required')
    check(re.findall('^import (.+)$',src,re.M)==['Init'], 'proof imports')
    (folder/'Certificates.lean').write_text(src)
    os.environ['LEAN_PATH']=str(folder)
    out=run(['lean','-j1','--trust=0','-o','Certificates.olean','Certificates.lean'],wd=folder)
    names=['FixedPrefix.seven','Cover.sizes','Cover.patch_covers','Cover.assemble','Trade.noShorter','Slice.five']
    for name in names:
        m=re.search("'"+re.escape(name)+r"' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)",out)
        check(m, 'missing declaration: '+name)
        deps=m[1].split(', ') if m[1] else []
        check(set(deps)<={'propext','Classical.choice','Quot.sound'},'nonstandard dependency')
        event(name,dependencies=deps)
    # The damaged proof must fail at the changed bound, not during startup.
    target='155 ≤ (P ++ B).length'
    check(src.count(target)==1, 'proof mutation target')
    broken=src.replace(target,'156 ≤ (P ++ B).length')
    (folder/'Damaged.lean').write_text(broken)
    bad=run(['lean','-j1','--trust=0','Damaged.lean'],wd=folder,rc=1)
    check('Damaged.lean:' in bad and 'error' in bad and 'omega' in bad, 'proof mutation')
    event('negative-lean', rc=1, rejected=True)
    event('lean-kernel-start',version='4.36.0')
    result=run(['leanchecker','--fresh','-v','Certificates'],wd=folder,limit=1800)
    check('replaying Certificates with --fresh' in result,'kernel replay')
    event('lean-kernel',fresh=True,rc=0)


def main():
    with tempfile.TemporaryDirectory() as wd:
        folder=Path(wd).resolve()
        for name in ('distance','balls_full','score','balls'):
            run([os.environ.get('CXX','c++'),'-std=c++17','-O3',ROOT/(name+'.cpp'),'-o',folder/name])
        q4=quaternary();q5=eleven()
        cover(folder,'q4-10',4,10,4,q4)
        cover(folder,'q5-11',5,11,4,q5)
        a,b=nine(folder)
        c,core,patch,holes=ten(folder)
        for tag,q,n,r,original in [('q4-10',4,10,4,q4),('q5-11',5,11,4,q5),
                                    ('q5-9a',5,9,4,a),('q5-9b',5,9,4,b),('q5-10',5,10,5,c)]:
            cover(folder,'negative-'+tag,q,n,r,original[1:],-1)
        ts=''.join((DATA/'snake14.txt').read_text().split())
        n=path(ts);check(n==5871,'snake length')
        event('snake14',edges=n-1,vertices=n,pairs=n*(n-1)//2)
        for name,seq in [('repeated vertex','00'+ts),('chord','010')]:
            try: path(seq)
            except ValueError as err: check(str(err)==name,'wrong rejection')
            else: raise RuntimeError('damaged snake accepted')
            event('negative-'+name,rejected=True)
        proof(folder,bind_lean(core,patch,holes))
    event('complete',all_passed=True)

if __name__=='__main__': main()
