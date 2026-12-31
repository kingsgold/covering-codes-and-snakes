// Enumerate high-incidence disjoint packings on the 200 residual words
// of K5(9,4). Greedily extend distinct packings, then test short tails.
#include "../r12_codex/quotient.hpp"
#include <unordered_set>
struct Item {Mask m;int id;};
vector<Item> rows;
vector<int> through[200];
int last[14],maxrow;
int place(int x,int d){
    return x/25*25+(x+d)%5+5*((x/5+d/5)%5);
}
void read(){
    string dir="../r09_codex/scratch/q5d/";
    ifstream a(dir+"counts",ios::binary),b(dir+"index",ios::binary);
    vector<Item> bag[13];
    int count=0;
    for(int i=0;i<N;i++){
        int w=0,x[12];a.read((char*)&w,4);
        assert(a&&w>=0&&w<=12);
        b.read((char*)x,4*w);assert(b);
        count+=w;
        for(int t=0;t<25;t++){
            Mask m;for(int j=0;j<w;j++)m.set(place(x[j],t));
            if(w>=3)bag[w].push_back({m,i+t*N});
        }
    }
    assert(count==305960);
    for(int w=12;w>=3;w--){
        for(auto c:bag[w]){
            for(int j=0;j<4;j++)for(W x=c.m.a[j];x;x&=x-1)
                through[j*64+countr_zero(x)].push_back(rows.size());
            rows.push_back(c);
        }
        cout<<" >="<<w<<" "<<(last[w]=rows.size());
    }
    cout<<endl;
}
using Index=array<int,21>;
struct State{Mask m;Index r;};
struct Hash{
    size_t operator()(Mask m)const{
        W v=0;for(auto x:m.a)v=(v+x)*0x9e3779b97f4a7c15ULL,v^=v>>29;return v;
    }
};
int depth=0;
mt19937 gen;
void show(const State &a,int n){
    cout<<"top "<<n<<" residual "<<a.m.wt()<<" ids";
    for(int i=0;i<n;i++)cout<<" "<<rows[a.r[i]].id;
    cout<<endl;
}
int lo(Mask m){
    for(int i=0;i<4;i++)if(m.a[i])return 64*i+countr_zero(m.a[i]);
    return -1;
}
bool complete(State &a,int n){
    if(!a.m.wt()){show(a,n);return true;}
    if(n==21)return false;
    int cut=(a.m.wt()+20-n)/(21-n);
    if(cut>12)return false;
    if(n==20){
        for(int i:through[lo(a.m)]){
            if(i>=last[max(3,cut)])break;
            if(!(a.m-rows[i].m).wt()){a.r[n]=i;a.m={};show(a,21);return true;}
        }
        return false;
    }
    for(int i=0;i<last[max(3,cut)];i++){
        if((a.m&rows[i].m).wt()<cut)continue;
        auto prev=a.m;a.r[n]=i;a.m=a.m-rows[i].m;
        if(complete(a,n+1))return true;
        a.m=prev;
    }
    return false;
}
#include "tails.hpp"
bool pack(int width,int ceiling,int reps){
    vector<State> front{{full,{}}};
    for(int k=0;k<19;k++){
        int budget=width;
        int size=k<6?last[11]:k<11?last[10]:k<16?last[9]:last[8];
        if(k==0)size=last[12];
        int high=200,count=0;
        vector<State> bins[201];
        unordered_set<Mask,Hash> seen;
        int peak=200;
        for(auto &s:front){
            int first=k<ceiling&&k?s.r[k-1]+1:0;
            for(int i=first;i<size;i+=k?1:25){
                auto r=s.m-rows[i].m;int w=r.wt();
                if(w>high)continue;
                if(k<ceiling && (s.m.wt()-w!=rows[i].m.wt()))continue;
                if(!seen.emplace(r).second)continue;
                peak=min(peak,w);
                auto t=s.r;t[k]=i;
                bins[w].push_back({r,t});count++;
                while(count>=budget&&count-int(bins[high].size())>=budget)count-=bins[high--].size();
            }
        }
        front.clear();
        for(int w=peak;w<=high;w++){
            auto &b=bins[w];
            shuffle(b.begin(),b.end(),gen);
            for(auto&u:b)if(int(front.size())<budget)front.push_back(u);
        }
        if(front.empty()){cout<<"empty "<<k<<endl;return false;}
        cout<<k+1<<" "<<peak<<"-"<<high<<" n="<<front.size()<<endl;
        if(k>=15)show(front.front(),k+1);
        if(k==15){for(auto &v:front)if(tail::attempt(v,16))return true;cout<<"tested "<<tail::tests<<" branches "<<tail::children<<endl;return false;}
    }
    for(int i=0;i<min(reps,int(front.size()));i++)if(complete(front[i],19))return true;
    return false;
}
int main(int argc,char**argv){
    read();tail::init();gen.seed(stoi(argv[1]));
    for(int a=3;a<argc;a++)if(pack(stoi(argv[2]),stoi(argv[a]),2200))break;
}
