// Search for just five orbits instead of six. Identify states related
// by linear translations and scalar multiplication on the residual cube.
#include "../r12_codex/quotient.hpp"
#include <unordered_set>
struct Node {Mask r;array<int,5> v;};
struct Option {Mask m;int id;};
struct Hash{
    size_t operator()(const Mask&m)const{
        W a=0;
        for(auto x:m.a)a=a*0x9e3779b97f4a7c15ULL+x;
        a^=a>>31;a*=0x94d049bb133111ebULL;return a^(a>>27);
    }
};
struct Worker{
    const Space &s;
    const Core &c;
    int perm[100][200];
    Worker(const Space &t):s(t),c(s.C){
        for(int j=0;j<200;j++){
            int a=s.rep[j];
            for(int k=1;k<=4;k++){
                int y=c.scale[k][a/125]*125+plus5(0,a%125,k);
                for(int u=0;u<25;u++)perm[(k-1)*25+u][j]=s.move[u][s.f[y]];
            }
        }
    }
    Mask canonical(Mask m){
        // Normalize a smallest nonempty slice to contain its origin.
        int d[200],n=0,least=26;
        for(int k=0;k<4;k++)for(W x=m.a[k];x;x&=x-1)d[n++]=64*k+countr_zero(x);
        if(!n)return m;
        int ct[8]={};
        for(int k=0;k<n;k++)ct[d[k]/25]++;
        for(int x:ct)if(x)least=min(least,x);
        Mask best=full;
        int first=8;
        for(auto&p:perm)for(int i=0;i<n;i++){
            if(ct[d[i]/25]!=least)continue;
            int z=p[d[i]];
            if(z%25||z/25>first)continue;
            Mask y;for(int j=0;j<n;j++)y.set(p[d[j]]);
            if(z/25<first||y<best){best=y;first=z/25;}
            break;
        }
        return best;
    }
    void scan(int width,int take){
        vector<Option>A;
        for(int l=0;l<take;l++)for(int t:s.T){
            int id=s.rank[l].second+t*N;
            A.push_back({s.mask(id),id});
        }
        vector<Node> beam{{full,{}}};
        cout<<"h "<<s.h<<" peak "<<-s.rank.front().first;
        for(int level=0;level<5;level++){
            int limit=level<2?min(width,1200):width;
            if(level==4)limit=120;
            int maxwt=200,total=0;
            vector<Node> B[201];unordered_set<Mask,Hash> seen;
            int count=min(int(A.size()),level<2?8000:level==2?16000:level==3?27000:200000);
            for(auto &u:beam){
                int last=level?count:min(count,25*200);
                for(int i=0;i<last;i+=level?1:25){
                    auto r=u.r-A[i].m;int w=r.wt();
                    if(w>maxwt)continue;
                    if(!seen.insert(r).second)continue;
                    auto b=u.v;b[level]=A[i].id;
                    B[w].push_back({r,b});total++;
                    if(total>=limit*3)while(total-int(B[maxwt].size())>=limit*3)total-=B[maxwt--].size();
                }
            }
            beam.clear();seen.clear();
            for(int w=0;w<=maxwt&&int(beam.size())<limit;w++){
                for(auto &u:B[w]){
                    if(!seen.insert(canonical(u.r)).second)continue;
                    beam.push_back(u);
                    if(int(beam.size())==limit)break;
                }
            }
            cout<<" "<<beam.front().r.wt()<<"-"<<beam.back().r.wt()<<"/"<<beam.size()<<flush;
        }
        cout<<endl;
        ofstream out("scratch/five-"+to_string(s.h));
        for(auto &u:beam){
            out<<u.r.wt();
            for(int x:u.v)out<<" "<<x;
            out<<"\n";
        }
        assert(out.good());
    }
};
int main(int argc,char **argv){
    Core c(1);
    for(int i=3;i<argc;i++){
        Space s(c,stoi(argv[i]));
        Worker(s).scan(stoi(argv[1]),stoi(argv[2]));
    }
}
