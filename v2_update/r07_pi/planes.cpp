// Change the object being searched: start with 256 centres, not a 64-centre
// kernel. Delete a colour (64 centres) only if every syndrome fibre retains
// at least one covering centre. All 10,795 codimension-two colours are
// screened simultaneously by bit planes on the *differences* of fibre hits.
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <random>
#include <set>
#include <vector>
using namespace std;
using Clock=chrono::steady_clock;using V=vector<int>;using U=uint64_t;
using G=array<int,8>;
const int N=4096,S=256,P=10795,B=(P+63)/64;
inline int par(int v){return __builtin_parity(v);}
inline int wt(int x){return __builtin_popcount((x|(x>>1))&0x55555);}
mt19937 gen(270011);int r(int n){return int(gen()%n);}
struct Plane{int a,b;};
vector<Plane> planes;
U perpendicular[S][B];
vector<int> sphere[5];
void setup(){
 for(int j=0;j<5;j++)for(int i=0;i<N;i++)if(wt(i)<=j)sphere[j].push_back(i);
 for(int a=1;a<S;a++)for(int b=a+1;b<S;b++)if(b<(a^b)){
   int id=planes.size();planes.push_back({a,b});
   for(int t=0;t<S;t++)if(!par(a&t)&&!par(b&t))perpendicular[t][id>>6]|=U(1)<<(id%64);
 }
 assert(planes.size()==P);
}
struct Fibre{int n=0;uint8_t id[256];};
struct Trial{
    int x[S],cost,zero,single,two,three,kind;
    G g;
    void build(G input){
        g=input;x[0]=0;for(int i=1;i<S;i++)x[i]=x[i&(i-1)]^g[__builtin_ctz(i)];
    }
    void measure(int mode){
        static uint16_t count[N];fill_n(count,N,0);
        for(int t=0;t<S;t++)for(int v:sphere[4-wt(t)])count[v^x[t]]++;
        zero=single=two=three=0;for(int i:count){zero+=!i;single+=i==1;two+=i==2;three+=i==3;}
        kind=mode;
        cost=zero*500+single*100+two*(mode==0?5:mode==1?12:1)+three*(mode==1?3:1);
    }
    void fibres(Fibre *f)const{
        for(int i=0;i<N;i++)f[i].n=0;
        for(int t=0;t<S;t++)for(int v:sphere[4-wt(t)]){auto &z=f[v^x[t]];z.id[z.n++]=t;}
    }
};
// Row reduction fixes the last four quaternary coordinates, only changing
// the parametrisation of a fixed supercode. Fall back on another information set.
G canonical(G rows){
    for(int j=0;j<8;j++){
        int k=j;while(k<8&&!(rows[k]&(1<<(12+j))))k++;if(k==8)return G{};
        swap(rows[k],rows[j]);for(int i=0;i<8;i++)if(i!=j&&(rows[i]&(1<<(12+j))))rows[i]^=rows[j];
    }
    for(auto &a:rows)a&=4095;return rows;
}
G permute(G full){
    array<int,10> p;iota(p.begin(),p.end(),0);
    for(int tt=0;tt<200;tt++){
       if(tt)shuffle(p.begin(),p.end(),gen);
       G rows{};
       for(int i=0;i<8;i++)for(int j=0;j<10;j++)rows[i]|=((full[i]>>(2*p[j]))&3)<<(2*j);
       G c=canonical(rows);if(c!=G{})return c;
    }
    throw runtime_error("missing information set");
}
G spread(G g){for(int i=0;i<8;i++)g[i]|=1<<(12+i);return g;}
int encode(int x,int j){return par(x&planes[j].a)+2*par(x&planes[j].b);}
long long scanned=0,trials=0;int best=99,bestSize=208;set<G>visited;
int hitsAtMost2(const Trial &z,bool force=false){
    if(z.zero||z.single>2)return 3;
    if(!force&&!visited.insert(z.g).second)return 3;
    scanned++;
    static Fibre f[N];z.fibres(f);
    array<U,B> low,mid,hi;low.fill(0);mid.fill(0);hi.fill(0);
    // low,mid,hi encode counts 0,1,2 respectively. On 3 the plane dies.
    for(int i=0;i<B;i++)low[i]=perpendicular[0][i];
    V ord(N);iota(ord.begin(),ord.end(),0);sort(ord.begin(),ord.end(),[](int a,int b){return f[a].n<f[b].n;});
    V blocks(B);iota(blocks.begin(),blocks.end(),0);
    for(int u:ord){
        auto &m=f[u];int dif[256];for(int j=1;j<m.n;j++)dif[j]=m.id[0]^m.id[j];
        int nb=0;
        for(int b:blocks){
            U bad=low[b]|mid[b]|hi[b];if(!bad)continue;
            for(int j=1;j<m.n&&bad;j++)bad&=perpendicular[dif[j]][b];
            hi[b]=(hi[b]&~bad)|(mid[b]&bad);mid[b]=(mid[b]&~bad)|(low[b]&bad);low[b]&=~bad;
            if(hi[b]|mid[b]|low[b])blocks[nb++]=b;
        }
        blocks.resize(nb);if(blocks.empty())return 3;
    }
    int val=3;
    for(int b:blocks)for(U set=low[b]|mid[b]|hi[b];set;set&=set-1){
        int p=b*64+__builtin_ctzll(set);int n=(set&-set)&low[b]?0:(set&-set)&mid[b]?1:2;
        val=min(val,n);
        if(n<best){best=n;cout<<"FRONTIER holes="<<n<<" singletons="<<z.single<<" pairs="<<z.two<<" trial="<<trials<<" G";for(int x:z.g)cout<<" "<<x;cout<<" dual "<<planes[p].a<<" "<<planes[p].b<<endl;}
        // Reconstruct the uncovered ambient words by translation. Cross-check
        // every purported small residual, not just the best reported value.
        V missing,code;
        for(int t=0;t<S;t++)if(encode(t,p))code.push_back(z.x[t]|(t<<12));
        for(int u=0;u<N;u++){
            auto &h=f[u];int mask=0;for(int j=0;j<h.n;j++)mask|=1<<encode(h.id[j],p);
            if(__builtin_popcount(mask)==1)for(int t=0;t<S;t++)if(mask==(1<<encode(t,p)))missing.push_back((z.x[t]^u)|(t<<12));
        }
        assert(code.size()==192&&int(missing.size())==n*64);
        if(n==1){
            // Search singletons on the 64 uncovered words. All 2^20 centres
            // are eligible. Use the maximum radius-four weight as a cutoff.
            V cand;vector<U> masks;U left=~U(0);
            for(int x=0;x<(1<<20);x++){
                U a=0;for(int j=0;j<64;j++)if(wt(x^missing[j])<=4)a|=U(1)<<j;
                if(__builtin_popcountll(a)>=2){cand.push_back(x);masks.push_back(a);}
            }
            for(int k=0;k<15&&left;k++){
                int id=-1,top=0;
                for(int j=0;j<(int)cand.size();j++){int pc=__builtin_popcountll(left&masks[j]);if(pc>top){id=j;top=pc;}}
                if(id<0){code.push_back(missing[__builtin_ctzll(left)]);left&=left-1;}
                else{code.push_back(cand[id]);left&=~masks[id];}
            }
            if(left)continue;
        }else if(n==2)continue;
        if(int(code.size())<bestSize){
            bestSize=code.size();vector<unsigned char> reached(1<<20);
            for(int w:code)reached[w]=1;
            for(int i=0;i<4;i++){auto next=reached;for(int w=0;w<(1<<20);w++)if(reached[w])for(int j=0;j<10;j++)for(int a=1;a<4;a++)next[w^(a<<(2*j))]=1;reached.swap(next);}
            assert(count(reached.begin(),reached.end(),1)==(1<<20));
            cout<<"QUAT";for(int x:code)cout<<" "<<x;cout<<endl;
        }
    }
    return val;
}
int main(int argc,char**argv){
    int limit=stoi(argv[1]);gen.seed(stoul(argv[2]));setup();
    auto start=Clock::now();double next=30;
    auto elapsed=[&](){return chrono::duration<double>(Clock::now()-start).count();};
    vector<G> bases={{5688,10687,9617,15218,7133,5447,8087,9210},{14003,7270,11947,6034,2386,7679,1380,12476},{5688,10687,9617,15216,7133,5447,11503,4598}};
    vector<G> bank;
    for(auto a:bases){
        for(int j=0;j<6;j++)a[j]|=1<<(14+j);
        G g=permute(a);Trial z;z.build(g);z.measure(0);int v=hitsAtMost2(z,true);assert(v<=2);bank.push_back(g);
        cout<<"RECOVERY holes="<<v<<" zero="<<z.zero<<" one="<<z.single<<" two="<<z.two<<" three="<<z.three<<endl;
    }
    while(elapsed()<limit&&bestSize>192){
        int mode=r(3);Trial cur;cur.build(permute(spread(bank[r(bank.size())])));cur.measure(mode);
        const int rounds=1400;
        for(int it=0;it<rounds;it++){
            G g=cur.g;int col=r(6);int row=r(8);int m=r(10);
            if(m<5)g[row]^=(1+r(3))<<(2*col);
            else if(m<8){int a=1+r(255);for(int j=0;j<8;j++)if((a>>j)&1)g[j]^=1<<(col*2+r(2));}
            else if(m==8)g[row]^=1+r(4095);
            else{int b=r(8);if(b==row)continue;int bits=(1+r(3))<<(2*col);g[row]^=bits;g[b]^=bits;}
            Trial z;z.build(g);z.measure(mode);trials++;
            if(z.single<=2&&!z.zero){int v=hitsAtMost2(z);if(v<3&&bank.size()<2000)bank.push_back(g);}
            double temp=240.0*pow(0.015,it/double(rounds));
            if(z.cost<=cur.cost||generate_canonical<double,32>(gen)<exp((cur.cost-z.cost)/temp))cur=z;
            if((it%128)==0&&elapsed()>=limit)break;
        }
        if(elapsed()>next){cout<<"PROGRESS trials="<<trials<<" screens="<<scanned<<" best="<<best<<" sec="<<elapsed()<<endl;next+=90;}
    }
    cout<<"END trials="<<trials<<" screens="<<scanned<<" best="<<best<<" code="<<bestSize<<" sec="<<elapsed()<<endl;
}
