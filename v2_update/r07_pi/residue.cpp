// Weighted repair over the 200-point residual: explicitly split all 25-word
// orbits in length 9. For length 10 retain only a one-dimensional stabilizer.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <chrono>
#include <iostream>
#include <numeric>
#include <random>
#include <string>
#include <vector>
using namespace std;
using U=uint64_t;using Clock=chrono::steady_clock;
constexpr int P=200;
struct Mask{
    U a[4]{};
    void set(int i){a[i/64]|=U(1)<<(i%64);}
    int size()const{return __builtin_popcountll(a[0])+__builtin_popcountll(a[1])+__builtin_popcountll(a[2])+__builtin_popcountll(a[3]);}
    Mask operator|(const Mask& other)const{Mask out;for(int i=0;i<4;i++)out.a[i]=a[i]|other.a[i];return out;}
    Mask diff(const Mask& other)const{Mask out;for(int i=0;i<4;i++)out.a[i]=a[i]&~other.a[i];return out;}
    template<typename F>void each(F f)const{for(int i=0;i<4;i++)for(U t=a[i];t;t&=t-1)f(64*i+__builtin_ctzll(t));}
};
struct Choice{Mask m;int base,offset;};
vector<Choice> opts;
vector<int> by[P];
Mask all;
mt19937 gen(8031);
int pick(int n){assert(n>0);return int(gen()%n);}
int plus25(int a,int b){return (a%5+b%5)%5+5*((a/5+b/5)%5);}
int main(int argc,char**argv){
    double budget=stod(argv[1]);int k=stoi(argv[2]),limit=stoi(argv[3]);gen.seed(stoul(argv[4]));
    auto started=Clock::now();int npattern;cin>>npattern;
    for(int i=0;i<P;i++)all.set(i);
    for(int i=0;i<npattern;i++){
        int base,num;cin>>base>>num;vector<int> v(num);for(int&x:v){cin>>x;assert(x>=0&&x<P);}
        for(int j=0;j<25;j++){
            Mask m;for(int x:v)m.set(x/25*25+plus25(x%25,j));
            int id=opts.size();m.each([&](int u){by[u].push_back(id);});opts.push_back({m,base,j});
        }
    }
    if(opts.empty()){cout<<"empty filtered domain"<<endl;return 0;}
    for(auto &row:by){if(row.empty()){cout<<"incomplete filtered domain"<<endl;return 0;}shuffle(row.begin(),row.end(),gen);}
    cout<<"DOMAIN masks="<<opts.size()<<" degree0="<<by[0].size()<<endl;
    vector<int> best,sel(k,-1);int missing=201,low=201,age=0;
    array<int,P> penalties{};int tabu[32]{};int bumps=0;
    for(int it=1;;it++){
        if(it%512==0&&chrono::duration<double>(Clock::now()-started).count()>=budget){
            cout<<"STOP k="<<k<<" residual="<<low<<" moves="<<it<<" bumps="<<bumps<<endl;break;
        }
        if(age>4200||it==1){
            if(best.empty()||pick(4)==0)fill(sel.begin(),sel.end(),-1);else sel=best;
            int nd=2+pick(max(1,k/2));for(int j=0;j<nd;j++)sel[pick(k)]=-1;
            age=0;penalties.fill(0);fill_n(tabu,32,0);
        }
        int slot=pick(k);
        for(int i=0;i<k&&tabu[slot]>=it;i++)slot=(slot+1)%k;
        for(int i=0;i<k;i++)if(sel[i]<0){slot=i;break;}
        Mask used;
        for(int i=0;i<k;i++)if(i!=slot&&sel[i]>=0)used=used|opts[sel[i]].m;
        Mask avail=all.diff(used);int holes=avail.size();
        if(holes==0){sel.erase(sel.begin()+slot);--k;}
        else{
            Mask bad=sel[slot]<0?avail:avail.diff(opts[sel[slot]].m);
            if(!bad.size())bad=avail;
            int p=-1,cost=0;
            bad.each([&](int x){int r=1+pick(20)+penalties[x];if(r>cost){p=x;cost=r;}});
            const auto &pool=by[p];int sz=pool.size(),tries=min(sz,pick(12)==0?36:1000);
            int shift=pick(sz),id=-1,score=1000000,left=0,ties=0;bool useWeight=(it%5!=0);
            for(int a=0;a<tries;a++){
                int candidate=pool[(shift+a)%sz];if(candidate==sel[slot])continue;
                Mask rest=avail.diff(opts[candidate].m);int n=rest.size();int s=n*12;
                if(useWeight){if(s>score)continue;rest.each([&](int x){s+=penalties[x];});}
                if(s<score||(s==score&&!pick(++ties))){if(s<score)ties=1;score=s;left=n;id=candidate;}
                if(!n)break;
            }
            age++;if(id<0)continue;
            if(sel[slot]<0||left<=missing||pick(100)<(left==missing+1?39:7)){
                sel[slot]=id;missing=left;tabu[slot]=it+pick(k/2+1);
            }
            if(it%19==0&&sel[slot]>=0){
                Mask b=avail.diff(opts[sel[slot]].m);b.each([&](int x){penalties[x]=min(36,penalties[x]+4);});++bumps;
                if(it%19==0&&pick(8)==0)for(int &w:penalties)w=max(0,w-2);
            }
            if(missing&&find(sel.begin(),sel.end(),-1)==sel.end()&&missing<low){
                low=missing;best=sel;age=0;
                if(low<=4)cout<<"LOW "<<k<<" "<<low<<" "<<it<<endl;
            }
            if(missing)continue;
        }
        Mask result;vector<int> hit;
        for(int x:sel)if(x>=0){hit.push_back(x);result=result|opts[x].m;}
        assert(result.size()==P);
        cout<<"PATCH";for(int x:hit)cout<<" "<<opts[x].base<<" "<<opts[x].offset;cout<<endl;
        k=(int)hit.size()-1;if(k<limit)break;
        best.clear();sel.assign(k,-1);age=5000;missing=low=201;
    }
}
