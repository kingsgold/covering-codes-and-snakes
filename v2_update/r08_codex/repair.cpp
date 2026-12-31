#include <array>
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <unordered_map>
#include <unordered_set>
#include <vector>
#include <fstream>
using namespace std;
using U=uint64_t;
constexpr int N=78125;
int wt(U v){return __builtin_popcountll(v);}
int lo(U v){return __builtin_ctzll(v);}
using Row=array<uint8_t,40>;
vector<Row> raw(N);
struct Item{U x;int id,w;};
vector<Item> a;
vector<int> rows[60],chosen;unordered_map<U,int> done;
long long trials,limit;
int high,goal;
bool solve(U m,int k,int bound){
    int need=wt(m);
    if(!need)return true;
    if(need>k*bound||trials>=limit)return false;
    if(k==1){
        for(int i:rows[lo(m)]){
            if(a[i].w<need)break;
            ++trials;
            if((a[i].x&m)==m){chosen.push_back(a[i].id);return true;}
        }
        return false;
    }
    int cut=(need+k-1)/k;
    for(auto el:a){
        if(el.w<cut)return false;
        if(++trials>limit)return false;
        int w=wt(el.x&m);
        if(w>bound||w<cut||w*k<need)continue;
        if(k==goal&&el.id>=N*5)continue;
        chosen.push_back(el.id);
        if(solve(m&~el.x,k-1,w))return true;
        chosen.pop_back();
    }
    return false;
}
int main(int argc,char**argv){
    string i=argv[1];limit=stoll(argv[2]);goal=stoi(argv[3]);
    ifstream f("scratch/inc"+i,ios::binary);
    if(!f.read((char*)raw.data(),sizeof(Row)*N))return 1;
    int n,b,c,d;U left;
    while(cin>>n>>left>>b>>c>>d){
        vector<int> lines;for(U m=left;m;m&=m-1)lines.push_back(lo(m));
        if(n!=(int)lines.size()||n>12)return 2;
        U all=(1ULL<<(5*n))-1,top=all/31*16;
        a.clear();done.clear();chosen.clear();high=0;
        for(int q=0;q<5;++q){
            vector<int> pos;for(int j:lines)pos.push_back(j-j%5+(j%5+5-q)%5);
            for(int t=0;t<N;++t){
                U x=0;for(int j:pos)x=(x<<5)|raw[t][j];
                if(!x||done.count(x))continue;
                high=max(high,wt(x));
                for(int r=0;r<5;++r){
                    if(done.emplace(x,t+(q+5*r)*N).second)a.push_back({x,t+(q+5*r)*N,wt(x)});
                    x=((x&top)>>4)|((x&~top)<<1);
                }
            }
        }
        sort(a.begin(),a.end(),[](Item u,Item v){return u.w>v.w||(u.w==v.w&&u.id<v.id);});
        for(auto &r:rows)r.clear();
        for(int j=0;j<(int)a.size();++j)for(U m=a[j].x;m;m&=m-1)rows[lo(m)].push_back(j);
        trials=0;
        if(solve(all,goal,high)){
            cout<<"FOUND "<<i<<" "<<b<<" "<<c<<" "<<d<<" +";
            for(int j:chosen)cout<<" "<<j;
            cout<<endl;return 0;
        }
        cout<<n<<" "<<left<<" "<<high<<" "<<a.size()<<" "<<trials<<endl;
    }
}
