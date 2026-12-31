// Rank-5 parent certificate and private-ball intersection profiles. Inputs
// are the zero-miss pencils in the completed 339-kernel scan, not secrets.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
constexpr int Q=78125,T=625,K=125;
using Row=array<int,4>;
int scale5[5][Q],sum4[T][T],wt[Q],p5[8]={1,5,25,125,625,3125,15625,78125};
int digit(int a,int j){return a/p5[j]%5;}
int add(int a,int b){return sum4[a%T][b%T]+T*sum4[a/T][b/T];}
int neg(int a){return scale5[4][a];}
struct Error{int s,t;};
vector<Error> sphere;vector<int> low[5];int countG[Q];
void setup(){
    for(int x=0;x<Q;x++){
        for(int j=0;j<7;j++){
            int a=digit(x,j);wt[x]+=a!=0;
            for(int c=1;c<5;c++)scale5[c][x]+=(a*c%5)*p5[j];
        }
        for(int j=wt[x];j<=4;j++)low[j].push_back(x);
    }
    for(int a=0;a<T;a++)for(int b=0;b<T;b++)for(int j=0;j<4;j++)sum4[a][b]+=(digit(a,j)+digit(b,j))%5*p5[j];
}
void project(Row g){
    fill_n(countG,Q,0);sphere.clear();
    for(int t=0;t<T;t++){
        int shift=0;for(int j=0;j<4;j++)shift=add(shift,scale5[digit(t,j)][g[j]]);
        for(int x:low[4-wt[t]]){
            int s=add(x,neg(shift));sphere.push_back({s,t});++countG[s];
        }
    }
    assert(sphere.size()==95965);
}
int incidence(int x,int v,int first){
    int m=0;for(int t=first;t<5;t++)m+=countG[add(x,neg(scale5[t][v]))];return m;
}
void caps(int v){
    vector<Error> priv;
    for(auto e:sphere)if(incidence(add(e.s,v),v,1)==1)priv.push_back(e);
    int p=priv.size();assert(p>0&&p<65536);
    // (syndrome, suffix) is a linear bijection. A private error e is hit
    // from relative centre delta iff delta=e+b for a unique radius-4 error b.
    vector<uint16_t> count(size_t(Q)*T);
    for(auto e:priv)for(auto b:sphere)++count[add(e.s,b.s)*T+sum4[e.t][b.t]];
    assert(count[0]==p&&accumulate(count.begin(),count.end(),int64_t(0))==int64_t(p)*95965);
    for(int s=0;s<Q;s++)sort(count.begin()+s*T,count.begin()+(s+1)*T,greater<uint16_t>());
    int bound[K+1]{},single[T+1]{};
    for(int x=0;x<Q;x++){
        bool member=false;for(int t=1;t<5;t++)if(x==scale5[t][v])member=true;
        if(member)continue;
        // Multiplication by a nonzero scalar permutes the four colours.
        // The four inverse scalars form the same set as the four scalars.
        Row head{};for(int t=1;t<5;t++)head[t-1]=T*add(scale5[t][x],neg(v));
        int mass=0;for(int k=1;k<=T;k++){mass+=count[head[0]+k-1];single[k]=max(single[k],mass);}
        mass=0;
        for(int k=1;k<=K;k++){
            int j=0;for(int i=1;i<4;i++)if(count[head[i]]>count[head[j]])j=i;
            mass+=count[head[j]++];bound[k]=max(bound[k],mass);
        }
    }
    cout<<"PRIVATE "<<p<<endl;
    cout<<"ANY";for(int k=1;k<=K;k++)cout<<" "<<bound[k];cout<<endl;
    cout<<"SAME";for(int k=1;k<=T;k++)cout<<" "<<single[k];cout<<endl;
}
int main(){
    setup();ifstream src("parents.txt");int v,j=0;Row g{};
    while(src>>v>>g[0]>>g[1]>>g[2]>>g[3]){
        project(g);int first=-1,minimum=10000,twos=0;
        for(int x=0;x<Q;x++){
            int old=incidence(x,v,1);assert(old>=1);int total=old+countG[x];
            if(total<minimum)minimum=total,first=x;
            twos+=total==2;
        }
        assert(minimum>=2&&twos%5==0);
        cout<<"PARENT "<<j<<" "<<minimum<<" "<<first<<" "<<twos/5<<endl;
        if(!j){assert(v==22882);caps(v);}j++;
    }
    assert(src.eof()&&j==82);cout<<"PARENTS_DONE "<<j<<endl;
}
