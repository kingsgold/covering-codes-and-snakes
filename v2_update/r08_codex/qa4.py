from pathlib import Path
import subprocess,json
def review(binary):
    q4=Path('frontier/quaternary1/r07_pi/frames4.txt').read_text().splitlines()
    raw=Path('logs/quaternary1.raw').read_text().splitlines()
    assert len(q4)==98 and raw[-1]=='RUN_COMPLETE'
    pts=[s.split() for s in raw if s.startswith('PARENT4 ')]
    assert len(pts)==98
    fields=[]
    for i,(frm,p) in enumerate(zip(q4,pts)):
        assert p[:3]==['PARENT4',str(i),'2'] and p[6]=='private'
        fields.append(' '.join([frm]+p[3:6]+[p[7]]))
    data='\n'.join(fields)+'\n'
    r=subprocess.run([binary],input=data,capture_output=True,text=True,check=True)
    obj=json.loads(r.stdout)
    assert obj['private_range']==[89,472] and pts[0][-1]=='472' and obj['parents']==obj['pair_count']==98
    for k in ('single','arbitrary'):
        bounds=obj[k]
        f,=[s.split() for s in raw if s.startswith('CAP4 '+k+' ')]
        assert list(map(int,f[7:]))==bounds and int(f[3])+1==len(bounds)
        assert all(472*i>v*(i-1) for i,v in enumerate(bounds[:-1],1))
        assert 472*len(bounds)<=bounds[-1]*(len(bounds)-1)
    # Change one of the two witness centres to a different valid-length word.
    broken=data.replace('3130000320','3130000321',1)
    assert broken!=data and subprocess.run([binary],input=broken,capture_output=True,text=True).returncode==2
    obj['corrupt_pair_rejected']=True
    return obj
if __name__=='__main__':print(review('scratch/parent'))
