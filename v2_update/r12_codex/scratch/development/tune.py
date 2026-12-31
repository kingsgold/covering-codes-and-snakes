from pathlib import Path
p=Path("pair.cpp")
t=p.read_text()
a=t.index('            int size=')
b=t.index('            cout<<"tail',a)
p.write_text(t[:a]+'''            int size=1<<H.size(),all=size-1;
            vector<int> id(size,-1);
            int mark[1000]={},z=0;
            for(int x:H)if(!mark[x]){
                for(int k=0;k<5;k++)mark[C.tr(x,plus5(0,s.h,k))]=1<<z++;
            }
            assert(z==int(H.size()));
            int peak=0,top=all/31*16;
            for(int t:s.T){
                int index[1000];
                for(int x=0;x<1000;x++)index[x]=mark[C.tr(x,t)];
                for(int j=0;j<N;j++){
                    int m=0;for(int x:C.A[j])m|=index[x];
                    if(!m||id[m]!=-1)continue;
                    peak=max(peak,popcount(unsigned(m)));
                    for(int k=0;k<5;k++){
                        id[m]=j+N*plus5(t,s.h,k);
                        m=((m&top)>>4)|((m&~top)<<1);
                    }
                }
            }
''' +t[b:])
