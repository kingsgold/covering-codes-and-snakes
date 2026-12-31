// Select disjoint or nearly disjoint triples of five-point translates.
#include <array>
#include <cstdint>
#include <algorithm>
#include <iostream>
#include <unordered_map>
#include <unordered_set>
#include <vector>
using namespace std;
using U=uint64_t;
constexpr U ALL=(1ULL<<40)-1;
constexpr int N=78125;
int wt(U x){return __builtin_popcountll(x);}
U cycle5(U m){
    const U HIGH=ALL/31*16;
    return ((m&HIGH)>>4)|((m&~HIGH)<<1);
}
struct Move{U x;int id,w;};
int main(int argc,char**argv){
    int cut=stoi(argv[1]),peak=0;vector<Move> cand;
    array<unsigned char,40> row;
    unordered_set<U> seen;
    for(int i=0;i<N;++i){
        cin.read((char*)row.data(),40);if(!cin)return 2;
        U m=0;for(int j=0;j<40;++j)if(row[j])m|=1ULL<<j;
        int w=wt(m);peak=max(w,peak);
        if(w<cut-24)continue;
        for(int j=0;j<5;++j,m=cycle5(m))
            if(seen.insert(m).second)cand.push_back({m,i+j*N,w});
    }
    if(peak>12)return 3;
    sort(cand.begin(),cand.end(),[](Move a,Move b){return a.w>b.w||(a.w==b.w&&a.id<b.id);});
    unordered_set<U> tails;
    long long pairs=0,trips=0;
    for(auto a:cand){
        if(a.w*3<cut)break;
        if(a.id>=N)continue;
        for(auto b:cand){
            if(a.w+2*b.w<cut)break;
            if(b.w>a.w)continue;
            U u=a.x|b.x;int w=wt(u);
            if(w+b.w<cut)continue;
            ++pairs;
            for(auto c:cand){
                if(c.w+w<cut)break;
                if(c.w>b.w)continue;
                ++trips;
                U left=ALL^(u|c.x);
                if(wt(left)>40-cut)continue;
                U z=left,l=left;for(int k=0;k<4;++k){z=cycle5(z);l=min(z,l);}
                if(tails.insert(l).second)cout<<wt(left)<<" "<<left<<" "<<a.id<<" "<<b.id<<" "<<c.id<<"\n";
            }
        }
    }
    cerr<<"peak "<<peak<<" pairs "<<pairs<<" triples "<<trips<<" tails "<<tails.size()<<"\n";
}
