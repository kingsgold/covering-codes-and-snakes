// Rank-three generator classifications, GF(4) and GF(5), including zero
// and proportional columns. The seven free columns are an unordered multiset
// in PG(2,q) plus a zero symbol; e_0,e_1,e_2 form the information set.
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <queue>
#include <vector>
using namespace std;
using V=vector<int>;using Col=array<uint8_t,7>;using G=array<int,3>;
using Clock=chrono::steady_clock;
int choose[42][9];
void binomial(){for(int n=0;n<=41;n++){choose[n][0]=1;for(int k=1;k<=min(8,n);k++)choose[n][k]=choose[n-1][k-1]+choose[n-1][k];}}
int rank_of(const Col &a){int r=0;for(int j=0;j<7;j++)r+=choose[a[j]+j][j+1];return r;}
struct Line {uint16_t x[5];};

template<int Q> struct Test {
    static constexpr int N=Q*Q*Q*Q*Q*Q*Q, P=(N-1)/(Q-1), F=Q*Q+Q+2;
    static constexpr int R=Q==4?4:5;
    using Map=array<int,F>;
    int plus[Q][Q],mul[Q][Q],neg[Q],pw[11],sc[Q][N],id[N],proj[P],len[N],weight[N];
    int pairSum[625][625],small[F],label[125];
    Map perm[3],swap0[F];uint8_t bad[P+1];int countBad[P];
    vector<Line> lines;V pref[6],suffix;
    vector<uint8_t> marked;vector<Col> orbit;vector<G> reps;
    int classes=0,total=0,low=N,hist[10]{},ok=0;long long singles=0;
    int digit(int x,int j) const{return x/pw[j]%Q;}
    int add(int a,int b) const{
        if constexpr(Q==4)return a^b;
        else return pairSum[a%625][b%625]+625*pairSum[a/625][b/625];
    }
    void init(){
        pw[0]=1;for(int j=1;j<=10;j++)pw[j]=pw[j-1]*Q;
        for(int a=0;a<Q;a++){
            neg[a]=(Q==4?a:(Q-a)%Q);
            for(int b=0;b<Q;b++){
                plus[a][b]=Q==4?(a^b):(a+b)%Q;
                if constexpr(Q==4){int v=0;if(b&1)v^=a;if(b&2)v^=(a<<1)^((a&2)?7:0);mul[a][b]=v;}
                else mul[a][b]=(a*b)%Q;
            }
        }
        if constexpr(Q==4)assert(mul[2][2]==3&&mul[2][3]==1);
        int m=0,shorts=0;
        for(int x=0;x<N;x++){
            for(int j=0;j<7;j++){
                int u=digit(x,j);if(u){weight[x]++;len[x]=j+1;}
                for(int v=1;v<Q;v++)sc[v][x]+=pw[j]*mul[u][v];
            }
            for(int k=weight[x];k<=R;k++)pref[k].push_back(x);
            if(x==0||digit(x,len[x]-1)!=1)continue;
            proj[m]=x;for(int v=1;v<Q;v++)id[sc[v][x]]=m;
            if(x<pw[3]){
                suffix.push_back(x);small[++shorts]=x;
                for(int v=1;v<Q;v++)label[sc[v][x]]=shorts;
            }
            m++;
        }
        id[0]=P;assert(m==P&&shorts==F-1);
        if constexpr(Q==5)for(int a=0;a<625;a++)for(int b=0;b<625;b++)for(int j=0;j<4;j++)pairSum[a][b]+=pw[j]*plus[digit(a,j)][digit(b,j)];
        for(int j=0;j<F;j++){
            int x=small[j],a=digit(x,0),b=digit(x,1),c=digit(x,2);
            perm[0][j]=label[b+Q*a+Q*Q*c];
            perm[1][j]=label[b+Q*c+Q*Q*a];
            perm[2][j]=label[mul[a][2]+Q*b+Q*Q*c];
            if(!a)continue;
            int l=1;while(mul[l][a]!=1)++l;
            for(int k=0;k<F;k++){
                int z=small[k],d=mul[digit(z,0)][l];
                int e=plus[digit(z,1)][neg[mul[d][b]]];int f=plus[digit(z,2)][neg[mul[d][c]]];
                swap0[j][k]=label[d+Q*e+Q*Q*f];
            }
            assert(swap0[j][j]==label[1]);
        }
        if constexpr(Q==4){
            lines.reserve(size_t(P)*(P-1)/20);
            for(int i=0;i<P;i++)for(int j=0;j<i&&len[proj[j]]<len[proj[i]];j++){
                int u=proj[i],v=proj[j];if(digit(u,len[v]-1))continue;
                Line l{};l.x[0]=i;l.x[1]=j;
                for(int t=1;t<Q;t++)l.x[t+1]=id[u^sc[t][v]];
                lines.push_back(l);
            }
            assert(lines.size()==size_t(P)*(P-1)/20);
        }
        marked.resize(choose[F+6][7]);
    }
    G rows(Col x){G g{};for(int j=0;j<7;j++)for(int i=0;i<3;i++)g[i]+=pw[j]*digit(small[x[j]],i);return g;}
    void orbit_of(Col x){
        orbit.clear();orbit.push_back(x);marked[rank_of(x)]=1;
        auto push=[&](const Col &a,const Map &op,int replaced){
            Col b;for(int j=0;j<7;j++)b[j]=op[j==replaced?label[1]:a[j]];
            sort(b.begin(),b.end());int r=rank_of(b);
            if(!marked[r]){marked[r]=1;orbit.push_back(b);}
        };
        for(size_t i=0;i<orbit.size();i++){
            Col a=orbit[i];for(auto &p:perm)push(a,p,-1);
            for(int j=0;j<7;j++)if((!j||a[j]!=a[j-1])&&small[a[j]]%Q)push(a,swap0[a[j]],j);
        }
        total+=orbit.size();classes++;reps.push_back(rows(x));
    }
    void generate(Col a={},int pos=0){
        if(pos==7){if(!marked[rank_of(a)])orbit_of(a);return;}
        for(int j=pos?a[pos-1]:0;j<F;j++){a[pos]=j;generate(a,pos+1);}
    }
    void mark(const G &g){
        fill_n(bad,P+1,1);for(int x:pref[R])bad[id[x]]=0;
        for(int t:suffix){
            int y=0;for(int j=0;j<3;j++)y=add(y,sc[digit(t,j)][g[j]]);
            for(int x:pref[R-weight[t]])bad[id[add(y,x)]]=0;
        }
    }
    int direct(int v){
        int miss=0;for(int x=0;x<N;x++){
            bool hole=true;
            if constexpr(Q==5)hole=bad[id[x]];
            else for(int a=1;a<Q;a++)if(!bad[id[x^sc[a][v]]]){hole=false;break;}
            miss+=hole;
        }return miss;
    }
    void report(G g,int v,int value){
        if(value<=1||(Q==5&&value<=12)||value<low){
            assert(direct(v)==value);
            cout<<"FRAME "<<Q<<" "<<value<<" "<<v;for(int u:g)cout<<" "<<u;cout<<endl;
        }
        if(value<10)hist[value]++;
        low=min(low,value);singles+=value==1;ok+=value==0;
    }
    void measure(G g){
        mark(g);
        if constexpr(Q==5){report(g,0,4*accumulate(bad,bad+P,0));}
        else{
            copy_n(bad,P,countBad);
            for(auto &l:lines){
                int n=bad[l.x[0]]+bad[l.x[1]]+bad[l.x[2]]+bad[l.x[3]]+bad[l.x[4]];
                if(n<3)continue;
                for(int p:l.x){int m=n-bad[p];countBad[p]+=m==3?3:m==4?12:0;}
            }
            for(int j=0;j<P;j++)report(g,proj[j],countBad[j]);
        }
    }
    void run(){
        init();generate();
        assert(total==(int)marked.size()&&count(marked.begin(),marked.end(),1)==total);
        cout<<"ORBITS q="<<Q<<" labelled="<<total<<" reps="<<classes<<endl;
        // Regression against an independent previous near-kernel; the all-zero
        // free part is also a deliberately bad systematic generator.
        mark({});assert(direct(1)>0);
        if constexpr(Q==5){
            G control{};string c[]={"2014424","4411211","1141443"};
            for(int i=0;i<3;i++)for(int j=0;j<7;j++)control[i]+=(c[i][j]-'0')*pw[j];
            mark(control);assert(direct(0)==8);cout<<"CONTROL q=5 missing=8"<<endl;
        }
        for(auto g:reps)measure(g);
        cout<<"MINIMUM q="<<Q<<" min="<<low<<" zero="<<ok<<" single="<<singles<<" hist";
        for(int i:hist)cout<<" "<<i;cout<<endl;
    }
};
static Test<4> four;static Test<5> five;
int main(){binomial();auto t=Clock::now();four.run();five.run();cout<<"CLASSIFIED sec="<<chrono::duration<double>(Clock::now()-t).count()<<endl;}
