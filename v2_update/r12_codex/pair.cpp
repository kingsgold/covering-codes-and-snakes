// Search all 5-orbit prefixes supplied by scan, varying the final orbit.
// Compute feasibility of a two-ball tail on real words by subset DP.
#include "quotient.hpp"
#include <sstream>
struct Patch{
    const Space&s;
    vector<Mask> B;
    vector<int>I;
    vector<array<int,6>> found;
    set<Mask> seen,done;
    int minimum=201;
    Patch(const Space&q,int take):s(q){
        // allow arbitrary seed for the final orbit when take = 78124
        B.reserve(take*25);I.reserve(take*25);
        for(int j=0;j<take;j++)for(int t:s.T){
            int id=s.rank[j].second+t*N;
            B.push_back(s.mask(id));I.push_back(id);
        }
    }
    Mask canonical(Mask m){
        Mask best=m;
        int jlist[200],n=0;
        for(int i=0;i<200;i++)if((m.a[i>>6]>>(i&63))&1)jlist[n++]=s.rep[i];
        for(int k=1;k<=4;k++){
            int scaled[200];
            for(int j=0;j<n;j++){
                int x=jlist[j];scaled[j]=s.f[125*s.C.scale[k][x/125]+plus5(0,x%125,k)];
            }
            for(int l=0;l<25;l++){
                Mask a;for(int j=0;j<n;j++)a.set(s.move[l][scaled[j]]);
                best=min(best,a);
            }
        }
        return best;
    }
    void check(Mask m,array<int,6> sol){
        int holes=m.wt();
        minimum=min(minimum,holes);
        if(holes>4||!done.emplace(canonical(m)).second)return;
        const Core&C=s.C;
        vector<int> seeds(sol.begin(),sol.end()),patch=s.expand(seeds);
        auto H=C.missed(patch);
        assert(H.size()==size_t(holes*5));
        vector<int> extra;
        if(!H.empty()){
            // capacity bound, then compute every patch mask through half-word tables
            auto step=C.word(s.h*N); int fixed=count(step.begin(),step.end(),'0');
            if(fixed<5 && 2*((10-fixed)/(5-fixed))<5)return;
            int size=1<<H.size(),all=size-1;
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
            cout<<"tail "<<holes<<" peak "<<peak<<endl;
            if(2*peak<z)return;
            for(int b=1;b<size;b*=2)for(int j=0;j<size;j++)if(!(j&b)&&id[j]<0)id[j]=id[j+b];
            for(int j=0;j<size;j++)if(id[j]>=0&&id[all^j]>=0){
                extra.push_back(id[j]);if(j!=all&&j)extra.push_back(id[all^j]);else extra={id[all]};break;
            }
            if(extra.empty())return;
        }
        patch.insert(patch.end(),extra.begin(),extra.end());assert(C.missed(patch).empty());
        cout<<"SOLVED "<<C.id<<" "<<s.h;
        for(int i:sol)cout<<" "<<i;cout<<" +";for(int i:extra)cout<<" "<<i;cout<<endl;
        exit(0);
    }
    void extend(array<int,6>a){
        Mask r=full;
        for(int i=0;i<5;i++)r=r-s.mask(a[i]);
        if(!seen.insert(canonical(r)).second)return;
        vector<pair<Mask,int>> near;
        int lo=5;
        for(int j=0;j<int(B.size());j++){
            Mask m=r-B[j];int w=m.wt();lo=min(lo,w);
            if(w<=4)near.emplace_back(m,I[j]);
        }
        minimum=min(minimum,lo);
        sort(near.begin(),near.end(),[](auto&x,auto&y){return x.first.wt()<y.first.wt();});
        for(auto [m,i]:near){a[5]=i;check(m,a);}
    }
};
int main(int argc,char**argv){
    Core c(stoi(argv[1]));int h=stoi(argv[2]);Space s(c,h);
    Patch p(s,stoi(argv[3]));
    string name="scratch/scan"+to_string(c.id)+"-"+to_string(h);
    ifstream in(name);assert(in);
    int n,w;array<int,6>a;
    for(n=0;n<stoi(argv[4])&&in>>w;n++){
        for(auto &x:a)in>>x;
        for(int j=5;j>=0;j--){swap(a[j],a[5]);p.extend(a);swap(a[j],a[5]);}
    }
    cout<<"checked "<<p.seen.size()<<" best capped at 5 "<<p.minimum<<" tails "<<p.done.size()<<endl;
}
