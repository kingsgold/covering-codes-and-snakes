// Canonical rank-three projections W=GF(5)^5 -> GF(5)^3. Search two
// scalar orbits of 25-word cosets. Bit zero stands for zero, not a PG point.
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
using U=uint32_t;using V=vector<int>;using Mat=array<array<int,5>,3>;
using Clock=chrono::steady_clock;
int pg[125],sum3[125][125],power[6]={1,5,25,125,625,3125};
int digit(int x,int j){return x/power[j]%5;}
int times(int x,int a){int y=0;for(int i=0;i<3;i++)y+=(a*digit(x,i)%5)*power[i];return y;}
int pop(U x){return __builtin_popcount(x);}
void setup(){
    int n=0;
    for(int i=1;i<125;i++)if(!pg[i]){++n;for(int t=1;t<5;t++)pg[times(i,t)]=n;}
    assert(n==31);
    for(int a=0;a<125;a++)for(int b=0;b<125;b++)for(int i=0;i<3;i++)sum3[a][b]+=(digit(a,i)+digit(b,i))%5*power[i];
}
struct Frame{array<int,3> piv;Mat m;};
vector<Frame> frames(){
    vector<Frame> res;
    for(int i=0;i<5;i++)for(int j=i+1;j<5;j++)for(int k=j+1;k<5;k++){
        Frame f{{i,j,k},{}};V slot;
        for(int t=0;t<3;t++){
            f.m[t][f.piv[t]]=1;
            for(int l=f.piv[t]+1;l<5;l++)if(l!=j&&l!=k)slot.push_back(5*t+l);
        }
        int count=1;for(int s:slot)count*=5;
        for(int b=0;b<count;b++){
            int x=b;for(int s:slot){f.m[s/5][s%5]=x%5;x/=5;}
            res.push_back(f);
        }
    }
    assert(res.size()==20306);
    // The first 806 in this ordering need not be the old subfamily.
    stable_sort(res.begin(),res.end(),[](const Frame &a,const Frame &b){return (a.piv[2]==4)>(b.piv[2]==4);});
    assert(count_if(res.begin(),res.end(),[](const Frame&f){return f.piv[2]==4;})==806);
    return res;
}
struct Pattern{int base;V coords;};
struct Orbit{U mask;int base,t;};
vector<Pattern> patterns;
vector<Orbit> bag;
int project(const Frame& f,int x){
    int a=0;for(int i=0;i<3;i++){
        int v=0;for(int j=0;j<5;j++)v+=digit(x,j)*f.m[i][j];a+=power[i]*(v%5);
    }return a;
}
int main(int argc,char **argv){
    int n,peak,cap,cut=0;cin>>n>>peak>>cap;
    assert(n==4||n==5);int wanted=n==4?25:32;
    cut=max(1,wanted-1-peak);
    while(cap--){
        int x,k;cin>>x>>k;V p(k);for(auto &z:p)cin>>z;
        assert(k>=cut&&k<=peak);patterns.push_back({x,p});
    }
    auto start=Clock::now();double limit=stod(argv[1]);
    setup();auto space=frames();int scanned=0;long long pairs=0,near=0;
    bool found=false;uint64_t nearPrinted=0;
    for(const auto &f:space){
        if(n==4&&f.piv[2]!=4)continue;
        if(chrono::duration<double>(Clock::now()-start).count()>=limit)break;
        U target=~U(0);if(n==4){target=0;for(int i=25;i<125;i++)target|=1u<<pg[i];}
        assert(pop(target)==wanted);bag.clear();scanned++;
        for(auto &c:patterns){
            V pts;bool seen[125]={};
            for(int u:c.coords){int x=project(f,u);if(!seen[x])pts.push_back(x),seen[x]=true;}
            if(int(pts.size())<cut)continue;
            for(int t=0;t<125;t++){
                U mask=0;for(int x:pts)mask|=1u<<pg[sum3[t][x]];
                mask&=target;
                if(pop(mask)>=cut)bag.push_back({mask,c.base,t});
            }
        }
        sort(bag.begin(),bag.end(),[](const Orbit &a,const Orbit &b){return pop(a.mask)>pop(b.mask);});
        bool gotNear=false;
        for(int i=0;i<int(bag.size())&&!found;i++){
            auto a=bag[i];if(2*pop(a.mask)<wanted-1)break;
            for(int j=i;j<int(bag.size());j++){
                auto b=bag[j];if(pop(a.mask)+pop(b.mask)<wanted-1)break;
                U miss=target&~(a.mask|b.mask);pairs++;
                if(miss&&(miss&(miss-1)))continue;
                if(miss){++near;if(gotNear||nearPrinted>=512)continue;gotNear=true;nearPrinted++;}else found=true;
                cout<<"ORBIT";
                for(auto row:f.m)for(int y:row)cout<<" "<<y;
                int missId=-1;
                if(miss)for(int u=0;u<125;u++)if(miss==(1u<<pg[u])){missId=u;break;}
                cout<<" "<<a.base<<" "<<a.t<<" "<<b.base<<" "<<b.t<<" "<<missId<<endl;
                if(found)break;
            }
        }
        if(found)break;
    }
    cout<<"QUOTIENT frames="<<scanned<<" expected="<<(n==4?806:20306)<<" pairs="<<pairs<<" near="<<near<<" exact="<<found<<" sec="<<chrono::duration<double>(Clock::now()-start).count()<<endl;
}
