// Five full orbits and a non-equivariant patch of at most seven words.
#include "quotient.hpp"
#include <unordered_set>
struct Item { W m; int id; bool first; };
struct Patch {
    const Space&s;
    vector<int> ids;
    vector<Item> by[61];
    int peak=0,goal;
    long long trials=0,limit;
    Patch(const Space&sp):s(sp){}
    bool solve(W r,int k,int cap){
        if(!r)return true;
        int n=popcount(r);if(!k||n>cap*k||trials>=limit)return false;
        int need=(n+k-1)/k;
        for(int w=peak;w>=need;w--)for(const auto&x:by[w]){
            if(++trials>limit)return false;
            if(k==goal&&!x.first)continue;
            W v=r&x.m;int t=popcount(v);
            if(t>cap||t<need)continue;
            ids.push_back(x.id);
            if(solve(r^v,k-1,t))return true;
            ids.pop_back();
        }
        return false;
    }
    bool search(const vector<int>&a,int budget){
        const Core&C=s.C;auto pref=s.expand(a);
        auto H=C.missed(pref);int n=H.size();
        assert(n<=60&&n>0);
        W all=(W(1)<<n)-1,top=all/31*16,mark[1000]={};int z=0;
        for(int x:H)if(!mark[x])for(int k=0;k<5;k++)mark[C.tr(x,plus5(0,s.h,k))]=W(1)<<z++;
        assert(z==n);
        unordered_set<W> seen;
        for(int t:s.T){
            W index[1000];for(int j=0;j<1000;j++)index[j]=mark[C.tr(j,t)];
            for(int i=0;i<N;i++){
                W mask=0;for(int x:C.A[i])mask|=index[x];
                if(!mask||seen.contains(mask))continue;
                int w=popcount(mask);peak=max(peak,w);
                for(int k=0;k<5;k++){
                    if(seen.insert(mask).second)by[w].push_back({mask,i+N*plus5(t,s.h,k),!k});
                    mask=((mask&top)>>4)|((mask&~top)<<1);
                }
            }
        }
        for(goal=min(5,budget);goal<=budget;goal++){
            trials=0;limit=goal==budget?60000000:6000000;
            bool ok=solve(all,goal,peak);
            cout<<"dir "<<s.h<<" holes "<<n<<" peak "<<peak<<" k "<<goal<<" tests "<<trials<<endl;
            if(!ok)continue;
            pref.insert(pref.end(),ids.begin(),ids.end());assert(C.missed(pref).empty());
            cout<<"SOLVED "<<C.id<<" "<<s.h;for(int i:a)cout<<" "<<i;cout<<" +";for(int i:ids)cout<<" "<<i;cout<<endl;
            return true;
        }
        return false;
    }
};
#ifndef PLANE_SEARCH
int main(int argc,char**argv){
    Core c(1);
    for(int k=3;k<argc;k++){
        int h=stoi(argv[k]);Space s(c,h);
        ifstream in("scratch/scan1-"+to_string(h));assert(in);
        set<pair<int,vector<int>>> q;int d;array<int,6>t;
        while(in>>d){
            for(int&v:t)in>>v;
            for(int j=0;j<6;j++){
                vector<int>a(t.begin(),t.end());a.erase(a.begin()+j);sort(a.begin(),a.end());
                Mask r=full;for(int v:a)r=r-s.mask(v);
                if(r.wt()<=12)q.emplace(r.wt(),a);
            }
        }
        int count=0;
        for(auto &[n,a]:q){
            if(++count>stoi(argv[1]))break;
            if(Patch(s).search(a,stoi(argv[2])))return 0;
        }
    }
}
#endif
