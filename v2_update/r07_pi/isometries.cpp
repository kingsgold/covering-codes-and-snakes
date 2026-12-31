// Find small unions of complete monomial orbits. The generator and residual
// are supplied by Python. Incidence is rebuilt here by low-weight enumeration.
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;using U=uint64_t;using V=vector<int>;using Clock=chrono::steady_clock;
constexpr int N=78125,T=125,S=3125;
const int pw[]={1,5,25,125,625,3125,15625,78125,390625,1953125,9765625};
int dg(int x,int j){return x/pw[j]%5;}
int small[625][625],neg[N],wt[N];
int add(int a,int b){return small[a%625][b%625]+625*small[a/625][b/625];}
struct Act{int lo[S]{},hi[S]{};};
struct Mask{U m[4]{};
    Mask operator|(const Mask&z)const{Mask a;for(int i=0;i<4;i++)a.m[i]=m[i]|z.m[i];return a;}
    bool has(int j)const{return (m[j/64]>>(j%64))&1;}
    bool put(int j){if(has(j))return false;m[j/64]|=U(1)<<(j%64);return true;}
};
struct Entry{Mask m;int rep,score;};
int sz,lab[1000],weight[256];
vector<int> inc[N],prefixes[6];
vector<Entry> by[37];
struct Index{
    V order;vector<vector<U>> rows;
    void make(const vector<Entry>&bag){
        int n=bag.size();V count(sz);rows.assign(sz,vector<U>((n+63)/64));
        for(int i=0;i<n;i++)for(int t=0;t<4;t++)for(U a=bag[i].m.m[t];a;a&=a-1){
            int j=64*t+__builtin_ctzll(a);assert(j<sz);rows[j][i/64]|=U(1)<<(i%64);count[j]++;
        }
        order.resize(sz);iota(order.begin(),order.end(),0);
        sort(order.begin(),order.end(),[&](int a,int b){return count[a]<count[b];});
    }
    int covering(const Mask&have,const vector<Entry>&bag,int need)const{
        if(bag.empty()||bag.front().score<need)return -1;
        int missing[256],k=0;for(int j:order)if(!have.has(j))missing[k++]=j;
        if(!k)return -2;
        for(int i=0;64*i<int(bag.size())&&bag[64*i].score>=need;i++){
            U bits=rows[missing[0]][i];for(int j=1;bits&&j<k;j++)bits&=rows[missing[j]][i];
            if(bits)return 64*i+__builtin_ctzll(bits);
        }
        return -1;
    }
} lookup[37];
int score(const Mask&h){int c=0;for(int t=0;t<4;t++)for(U a=h.m[t];a;a&=a-1)c+=weight[64*t+__builtin_ctzll(a)];return c;}
int main(int argc,char **argv){
    int n;cin>>n>>sz;assert(sz>0&&sz<=256);
    int shift[T],u[8];for(int&x:shift)cin>>x;for(int&x:u)cin>>x;for(int&x:lab){cin>>x;weight[x]++;}
    vector<Act> group(n);
    for(auto &g:group){
        int p[10],c[10];for(int&x:p)cin>>x;for(int&x:c)cin>>x;
        for(int i=0;i<S;i++)for(int j=0;j<10;j++){
            int &z=p[j]<5?g.lo[i]:g.hi[i];z+=pw[j]*(dg(i,p[j]%5)*c[j]%5);
        }
    }
    assert(cin);
    for(int a=0;a<625;a++)for(int b=0;b<625;b++)for(int j=0;j<4;j++)small[a][b]+=(dg(a,j)+dg(b,j))%5*pw[j];
    for(int x=0;x<N;x++){
        for(int j=0;j<7;j++){int z=dg(x,j);wt[x]+=z!=0;neg[x]+=(5-z)%5*pw[j];}
        for(int r=wt[x];r<=5;r++)prefixes[r].push_back(x);
    }
    for(int i=0;i<8;i++)for(int t=0;t<T;t++){
        int base=add(u[i],shift[t]);for(int d:prefixes[5-wt[t]])inc[add(base,d)].push_back(i*T+t);
    }
    int peak=0;for(auto &v:inc)peak=max(peak,int(v.size()));
    vector<uint8_t> used(N*T);int orbits=0,best=0;long long claimed=0;
    for(int y=0;y<N*T;y++)if(!used[y]){
        int cost=0;for(auto &g:group){int z=g.lo[y%S]+g.hi[y/S];if(!used[z]){cost++;used[z]=1;}}
        assert(cost>0&&n%cost==0);orbits++;claimed+=cost;
        if(cost>36)continue;
        int b=y/N,i=add(y%N,neg[shift[b]]),hits=0;Mask m;
        for(int j:inc[i]){int l=lab[j/T*T+small[j%T][b]];if(m.put(l))hits+=weight[l];}
        if(!hits)continue;
        assert(hits<=cost*peak);best=max(best,hits);
        if(hits==1000){cout<<"CENTRES "<<y<<endl;return 0;}
        by[cost].push_back({m,y,hits});
    }
    assert(claimed==N*T);
    V sizes;
    for(int d=1;d<=36;d++)if(!by[d].empty()){
        sort(by[d].begin(),by[d].end(),[](const Entry &a,const Entry&b){return a.score>b.score;});
        lookup[d].make(by[d]);sizes.push_back(d);
    }
    cout<<"ORBITS "<<orbits<<" max="<<best<<" domains";for(int d:sizes)cout<<" "<<d<<":"<<by[d].size()<<":"<<by[d].front().score;cout<<endl;
    auto start=Clock::now();int limit=stoi(argv[1]);long long tests=0;
    auto expired=[&](){return !(++tests&1023)&&chrono::duration<double>(Clock::now()-start).count()>limit;};
    // Order the first two orbits by mass, not by their cardinality.
    for(int i:sizes)for(int j:sizes)if(i+j<=36){
        for(auto &a:by[i]){
            if(a.score<500||a.score+by[j][0].score<1000)break;
            if(expired()){cout<<"PAIR_LIMIT "<<tests<<endl;return 0;}
            int k=lookup[j].covering(a.m,by[j],1000-a.score);
            if(k>=0){cout<<"CENTRES "<<a.rep<<" "<<by[j][k].rep<<endl;return 0;}
        }
    }
    cout<<"PAIR_COMPLETE "<<tests<<endl;
    // Try high-coverage leading orbits first; a partial traversal is never
    // counted as an impossibility result for triples.
    for(int rank=0;rank<50;rank++)for(int i:sizes)if(rank<int(by[i].size())){
        auto &a=by[i][rank];if(a.score<334)continue;
        for(int j:sizes)for(int k:sizes)if(i+j+k<=36){
            for(auto &b:by[j]){
                if(a.score+b.score+by[k][0].score<1000)break;
                if(expired()){cout<<"TRIPLE_LIMIT "<<tests<<endl;return 0;}
                if(b.rep==a.rep)continue;
                Mask h=a.m|b.m;int need=1000-score(h);
                if(need>by[k][0].score)continue;
                int z=lookup[k].covering(h,by[k],need);
                if(z>=0){cout<<"CENTRES "<<a.rep<<" "<<b.rep<<" "<<by[k][z].rep<<endl;return 0;}
            }
        }
    }
    cout<<"TRIPLE_SAMPLE "<<tests<<endl;
}
