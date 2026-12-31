"""Fixed-endpoint parity screen. No UNSAT claim about unrestricted snakes.

Each edge flips one bit, hence flips the parity of the word's weight. Given
actual endpoints, the +1 length variant of a path is impossible. Emit a
propositional proof for that relaxation, not a global bound on the cube.
"""
from pathlib import Path
import sys

def cnf(length,odd):
    clauses=[]
    for i in range(1,length+1):clauses.extend([(i,i+1),(-i,-i-1)])
    end=length+1
    clauses.extend([(1,end),(-1,-end)] if odd else [(1,-end),(-1,end)])
    return clauses

def rup(db,clause):
    # Repeated unit propagation in file order. Includes tautological resolvents.
    known={-x for x in clause}
    if any(-x in known for x in known):return True
    while True:
        size=len(known)
        for c in db:
            if any(x in known for x in c):continue
            free=[x for x in c if -x not in known]
            if not free:return True
            if len(free)==1:known.add(free[0])
        if len(known)==size:return False

def drat_check(data,proof):
    # Addition-only DRAT; no deletion or binary syntax accepted.
    def parse(line):
        ints=tuple(map(int,line.split()))
        if not ints or ints[-1]!=0 or 0 in ints[:-1]: raise ValueError('terminator')
        return ints[:-1]
    header,*base=data.splitlines();p,kind,n,m=header.split()
    db=list(map(parse,base))
    if (p,kind)!=('p','cnf') or int(m)!=len(db) or any(abs(x)>int(n) for c in db for x in c):raise ValueError('header')
    rat=rup_count=0
    for c in map(parse,proof.splitlines()):
        if rup(db,c):rup_count+=1
        else:
            if not c:raise ValueError('empty not RUP')
            pivot=c[0]
            for d in db:
                if -pivot not in d:continue
                res=(set(c)-{pivot})|(set(d)-{-pivot})
                if not rup(db,res):raise ValueError('RAT failure')
            rat+=1
        db.append(c)
    if db[-1]:raise ValueError('no contradiction')
    return rat,rup_count

def certificate(tr):
    length=len(tr); end=0
    for c in tr:end^=1<<int(c,36)
    odd=end.bit_count()%2
    # Positive recovery with BOTH possible starting colours; no forced layer.
    ok=cnf(length,odd)
    for initial in (0,1):
        def sat(lit):return ((abs(lit)-1+initial)%2)==(lit>0)
        assert all(any(sat(x) for x in clause) for clause in ok)
    # Keep both layer orientations. Guarding each edge by both signs of
    # the orientation bit is logically equivalent to its unguarded clause.
    orient=length+3; var=orient+1
    wrong=[(sign,a,b) for a,b in cnf(length+1,odd) for sign in (orient,-orient)]
    # RAT extension z <-> x_0. No edge propagates yet. RUP first excludes
    # orientation zero under both z values, then excludes the remaining case.
    proof=f'{var} -1 0\n-{var} 1 0\n{orient} {var} 0\n{orient} -{var} 0\n{orient} 0\n{var} 0\n0\n'
    data=f'p cnf {orient} {len(wrong)}\n'+''.join(f'{s} {a} {b} 0\n' for s,a,b in wrong)
    assert drat_check(data,proof)==(2,5)
    try:drat_check(data,'0\n')
    except ValueError:pass
    else:raise AssertionError('accepted missing steps')
    return data,proof

if __name__=='__main__':
    for f in sorted(Path('records').glob('snake*.txt')):
        tr=''.join(f.read_text().split());data,proof=certificate(tr)
        folder=Path('parity');folder.mkdir(exist_ok=True)
        file=folder/(f.stem+'-fixed-plus-one')
        file.with_suffix('.cnf').write_text(data);file.with_suffix('.drat').write_text(proof)
        print('PARITY',f.name,'positive=2 RAT=2 RUP=5 corrupt=rejected')
    print('PARITY_DONE')
