// Keep four of each scan sample's orbits and search the whole quotient
// for two orbits whose union covers the remaining target lines.
#include "quotient.hpp"
using Four=array<int,4>;
int main(int argc,char**argv){
    Core c(1);
    for(int a=2;a<argc;a++){
        int h=stoi(argv[a]);Space s(c,h);
        vector<Mask>M;
        for(int t:s.T)for(int u=0;u<N;u++)M.push_back(s.mask(u+t*N));
        auto id=[&](int j){return j%N+N*s.T[j/N];};
        ifstream in("scratch/scan1-"+to_string(h));assert(in);
        set<pair<int,Four>> q;
        int d;array<int,6> v;
        while(in>>d){
            for(int&x:v)in>>x;
            for(unsigned z=0;z<64;z++)if(popcount(z)==4){
                Mask r=full;Four u;int b=0;
                for(int j=0;j<6;j++)if(z>>j&1)u[b++]=v[j],r=r-s.mask(v[j]);
                sort(u.begin(),u.end());q.emplace(r.wt(),u);
            }
        }
        int count=0;vector<int> B[51];set<Mask> seen;
        for(auto [w,u]:q){
            Mask r=full;for(int x:u)r=r-s.mask(x);
            if(!seen.emplace(r).second)continue;
            if(++count>stoi(argv[1]))break;
            int peak=0;
            for(auto &b:B)b.clear();
            for(int j=0;j<int(M.size());j++){
                int n=(r&M[j]).wt();
                if(n>=w/2-9)B[n].push_back(j);
                peak=max(n,peak);
            }
            if(count<4)cout<<"dir "<<h<<" size "<<w<<" peak "<<peak<<endl;
            for(int p=peak;p*2>=w;p--)for(int i:B[p]){
                Mask rem=r-M[i];
                for(int k=max(0,w-p);k<=p;k++)for(int j:B[k])if(!(rem-M[j]).wt()){
                    vector<int> sol(u.begin(),u.end());sol.push_back(id(i));sol.push_back(id(j));
                    assert(c.missed(s.expand(sol)).empty());
                    cout<<"SOLVED 1 "<<h;for(int x:sol)cout<<" "<<x;cout<<" +"<<endl;
                    return 0;
                }
            }
        }
        cout<<"dir "<<h<<" tested "<<seen.size()<<" of "<<q.size()<<endl;
    }
}
