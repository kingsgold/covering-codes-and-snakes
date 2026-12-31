// Arithmetic four-coset coverings in GF(5)^11. For each fixed dimension-4
// systematic kernel H, screen all directions in PG(6,5) by line incidence.
// Only the completed base scans are exhaustive; the kernel pool is sampled.
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <random>
#include <set>
#include <string>
#include <vector>
using namespace std;
using G=array<int,4>; using Clock=chrono::steady_clock;
constexpr int N=78125,P=(N-1)/4;
constexpr int pow5[8]={1,5,25,125,625,3125,15625,78125};
int digit(int x,int i){return x/pow5[i]%5;}
int asnum(string s){int a=0;for(int j=0;j<7;j++)a+=(s[j]-'0')*pow5[j];return a;}
int scale[5][N],id[N],weight[N],pivot[N],rep[P],sum3[125][125];
int add(int a,int b){return sum3[a%125][b%125]+125*sum3[a/125%125][b/125%125]+15625*((a/15625+b/15625)%5);}
struct Line{uint16_t a,b,c,d,e,f;};
vector<Line> lines;
vector<int> pref[5],suffix;
void setup(){
    int num=0;
    for(int x=0;x<N;x++){
        for(int i=0;i<7;i++){
            int t=digit(x,i);
            if(t)++weight[x],pivot[x]=i;
            for(int j=1;j<5;j++)scale[j][x]+=(j*t%5)*pow5[i];
        }
        for(int j=weight[x];j<=4;j++)pref[j].push_back(x);
        if(!x||digit(x,pivot[x])!=1)continue;
        rep[num]=x;
        for(int j=1;j<5;j++)id[scale[j][x]]=num;
        if(x<625)suffix.push_back(x);
        ++num;
    }
    assert(num==P&&suffix.size()==156);id[0]=P;
    for(int a=0;a<125;a++)for(int b=0;b<125;b++)for(int j=0;j<3;j++)sum3[a][b]+=(digit(a,j)+digit(b,j))%5*pow5[j];
    // Unique reduced echelon basis: pivots high to low, other pivot clear.
    lines.reserve(size_t(P)*(P-1)/30);
    for(int i=0;i<P;i++){
        int u=rep[i];
        for(int j=0;j<i&&pivot[rep[j]]<pivot[u];j++){
            int v=rep[j];if(digit(u,pivot[v]))continue;
            Line l{(uint16_t)i,(uint16_t)j,(uint16_t)id[add(u,v)],(uint16_t)id[add(u,scale[2][v])],(uint16_t)id[add(u,scale[3][v])],(uint16_t)id[add(u,scale[4][v])]};
            lines.push_back(l);
        }
    }
    assert(lines.size()==size_t(P)*(P-1)/30);
    vector<int> incidence(P);
    for(auto l:lines)for(auto i:{l.a,l.b,l.c,l.d,l.e,l.f})++incidence[i];
    for(int d:incidence)assert(d==(P-1)/5);
    cout<<"PROJECTIVE points="<<num<<" lines="<<lines.size()<<" degree="<<incidence[0]<<endl;
}
uint8_t bad[P+1];int holes[P];
void mark(G rows){
    fill_n(bad,P+1,1);for(int x:pref[4])bad[id[x]]=0;
    for(int t:suffix){
        int y=0;for(int j=0;j<4;j++)y=add(y,scale[digit(t,j)][rows[j]]);
        for(int x:pref[4-weight[t]])bad[id[add(y,x)]]=0;
    }
}
void screen(){
    copy_n(bad,P,holes);
    for(auto l:lines){
        int count=bad[l.a]+bad[l.b]+bad[l.c]+bad[l.d]+bad[l.e]+bad[l.f];
        if(count<4)continue;
        // L minus v represents the 5 nonzero-transverse projective positions
        // on one affine coset of the direction. There are 4 such affine lines.
        for(int p:{l.a,l.b,l.c,l.d,l.e,l.f}){
            int without=count-bad[p];holes[p]+=without==4?4:without==5?20:0;
        }
    }
}
vector<int> direct(int j){
    vector<int> missing;
    for(int x=0;x<N;x++){
        bool fail=true;
        for(int k=1;k<5;k++)if(!bad[id[add(x,scale[k][rep[j]])]]){fail=false;break;}
        if(fail)missing.push_back(x);
    }
    assert(int(missing.size())==holes[j]);return missing;
}
int main(int argc,char **argv){
    double secs=stod(argv[1]);auto start=Clock::now();auto elapsed=[&](){return chrono::duration<double>(Clock::now()-start).count();};
    vector<G> basis;
    for(auto row:vector<array<string,4>>{{"0133312","3403444","1122404","1211012"},{"2312410","2214303","1242032","1340324"},{"0123312","3304444","1042142","1343324"}}){
        G g;transform(row.begin(),row.end(),g.begin(),asnum);basis.push_back(g);
    }
    int control[]={asnum("1412211"),asnum("4231110"),asnum("2111030")};
    mt19937 rng(7712114);setup();
    int trials=0,record=100000,small=0;double next=45;
    set<G> visited;
    auto run=[&](G g,int base){
        if(!visited.insert(g).second)return;
        ++trials;mark(g);screen();int low=*min_element(holes,holes+P);
        if(base>=0){
            int j=id[control[base]];assert(holes[j]==5);direct(j);
            // Independent affine checks including bad and good directions.
            for(int i=0;i<15;i++)direct(rng()%P);
            cout<<"FIXED "<<base<<" control="<<holes[j]<<" min="<<low<<" total="<<P<<" ball="<<N-4*accumulate(bad,bad+P,0)<<" hist";
            for(int k=0;k<=9;k++)cout<<" "<<count(holes,holes+P,k);cout<<endl;
        }
        record=min(record,low);
        for(int j=0;j<P;j++)if(holes[j]<=5){
            auto miss=direct(j);small++;
            cout<<"PENCIL "<<holes[j]<<" "<<rep[j];for(int x:g)cout<<" "<<x;for(int x:miss)cout<<" "<<x;cout<<endl;
        }
        if(elapsed()>=next){cout<<"SCAN kernels="<<trials<<" small="<<small<<" min="<<record<<" sec="<<elapsed()<<endl;next=elapsed()+90;}
    };
    for(int i=0;i<3;i++)run(basis[i],i);
    auto change=[](G &g,int x){int p=x/4;g[p/7]=add(g[p/7],pow5[p%7]*(x%4+1));};
    vector<array<int,3>> moves;
    for(int a=0;a<112;a++)for(int j=0;j<3;j++){G g=basis[j];change(g,a);run(g,-1);}
    cout<<"ONE_ENTRY_DONE kernels="<<trials<<" min="<<record<<endl;
    for(int a=0;a<112;a++)for(int b=a+1;b<112;b++)if(a/4!=b/4)for(int j=0;j<3;j++)moves.push_back({j,a,b});
    shuffle(moves.begin(),moves.end(),rng);bool complete=true;
    for(auto [ix,a,b]:moves){
        if(elapsed()>=secs||record==0){complete=false;break;}
        G g=basis[ix];change(g,a);change(g,b);run(g,-1);
    }
    cout<<"SUMMARY kernels="<<trials<<" small="<<small<<" low="<<record<<" all_two="<<complete<<" sec="<<elapsed()<<endl;
}
