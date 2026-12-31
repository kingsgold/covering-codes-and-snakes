// Four complete 5-word orbits, followed by at most three arbitrary points.
// The skipped quotient rows are explicitly forbidden from later orbit masks.
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <unordered_set>
#include <vector>
using namespace std;
using U=uint64_t;using V=vector<int>;using Clock=chrono::steady_clock;
const int N=78125, K=40;const U FULL=(U(1)<<K)-1;
struct Move{U mask;int id,hits;};
using Row=array<uint8_t,K>;
int pc(U x){return __builtin_popcountll(x);}
int rot(int m,int z){return (m<<z&31)|(m>>(5-z));}
vector<Row> at(N);vector<Move> pool;V first,by[K],path,extra;
int peak=0;long long nodes,tailTests,probes;bool timeoutFlag;
Clock::time_point stop;unordered_set<U> failed;
int shift(int a,int s){return a-a%5+(a%5+s)%5;}
bool expire(){if(Clock::now()<stop)return false;timeoutFlag=true;return true;}

bool patch(U left){
    if(!left){extra.clear();return true;}
    if(failed.count(left))return false;
    if(expire())return false;
    tailTests++;V a;for(U m=left;m;m&=m-1)a.push_back(__builtin_ctzll(m));
    assert(!a.empty()&&a.size()<=3);
    // Translation of a scalar hit within its 5-point line is a bit rotation.
    // Only one witness per distinct 5/10/15-bit coverage mask is necessary.
    int sz=5*a.size(),all=(1<<sz)-1;V id(all+1,-1),masks;
    for(int q=0;q<5;q++){
        V pos;for(int u:a)pos.push_back(shift(u,5-q));
        for(int i=0;i<N;i++){
            int base=0;for(int j=0;j<(int)a.size();j++)base|=int(at[i][pos[j]])<<(5*j);
            if(!base||id[base]>=0)continue;
            for(int z=0;z<5;z++){
                int mask=0;for(int j=0;j<(int)a.size();j++)mask|=rot(at[i][pos[j]],z)<<(5*j);
                if(id[mask]>=0)continue;
                id[mask]=(q+5*z)*N+i;masks.push_back(mask);
            }
        }
    }
    assert(!masks.empty());sort(masks.begin(),masks.end(),[](int x,int y){return pc(x)>pc(y);});
    int hi=pc(masks[0]);if(3*hi>=sz){
        V sup=id;
        for(int b=1;b<=all;b*=2)for(int w=0;w<=all;w++)if(!(w&b)&&sup[w]<0)sup[w]=sup[w|b];
        if(id[all]>=0){extra={id[all]};return true;}
        for(int x:masks){int need=all^x;if(sup[need]>=0){extra={id[x],sup[need]};return true;}}
        for(int x:masks){
            if(3*pc(x)<sz)break;
            for(int y:masks){
                if(pc(x)+pc(y)+hi<sz)break;
                int need=all&~(x|y);if(pc(need)>hi)continue;
                if(sup[need]>=0){extra={id[x],id[y],sup[need]};return true;}
            }
        }
    }
    // Rotate all leftover rows together by a common quotient translation.
    for(int q=0;q<5;q++){U m=0;for(int x:a)m|=U(1)<<shift(x,q);failed.insert(m);}
    return false;
}

bool solve(U left,U skipped,int k,int bound,int slack){
    if(pc(left)>k*bound+slack)return false;
    if(!k||!left)return patch(left|skipped);
    if((++nodes&1023)==0&&expire())return false;
    int z=-1;
    for(U m=left;m;m&=m-1){int i=__builtin_ctzll(m);if(z<0||by[i].size()<by[z].size())z=i;}
    int minhit=max(1,pc(left)-(k-1)*bound-slack);
    for(int i:by[z]){
        auto &a=pool[i];if(a.hits<minhit)break;
        if(a.hits>bound||(a.mask&skipped))continue;
        if((++probes&1048575)==0&&expire())return false;
        U next=left&~a.mask;if(pc(next)>(k-1)*bound+slack)continue;
        path.push_back(a.id);
        if(solve(next,skipped,k-1,bound,slack))return true;
        path.pop_back();if(timeoutFlag)return false;
    }
    U b=U(1)<<z;
    return slack&&solve(left^b,skipped|b,k,bound,slack-1);
}
int main(int argc,char **argv){
    int slack=stoi(argv[1]);assert(slack>=0&&slack<=3);
    cin.read((char*)at.data(),sizeof(Row)*N);assert(cin);
    vector<U> raw(N*5);
    for(int i=0;i<N;i++)for(int q=0;q<5;q++){
        U m=0;for(int j=0;j<K;j++)if(at[i][j])m|=U(1)<<shift(j,q);
        raw[q*N+i]=m;peak=max(peak,pc(m));
    }
    int cut=max(1,K-slack-3*peak);unordered_set<U> seen;
    for(int j=0;j<5*N;j++)if(pc(raw[j])>=cut&&seen.insert(raw[j]).second)pool.push_back({raw[j],j,pc(raw[j])});
    sort(pool.begin(),pool.end(),[](Move a,Move b){return a.hits>b.hits||(a.hits==b.hits&&a.id<b.id);});
    for(int i=0;i<int(pool.size());i++){
        auto m=pool[i];if(m.id<N&&4*m.hits>=K-slack)first.push_back(i);
        for(U v=m.mask;v;v&=v-1)by[__builtin_ctzll(v)].push_back(i);
    }
    stop=Clock::now()+chrono::seconds(stoi(argv[2]));bool found=false;
    for(int i:first){
        auto c=pool[i];path={c.id};
        if(solve(FULL^c.mask,0,3,c.hits,slack)){
            cout<<"ORBIT";for(int x:path)cout<<" "<<x;cout<<" EXTRA";for(int x:extra)cout<<" "<<x;cout<<endl;found=true;break;
        }
        if(timeoutFlag)break;
    }
    cout<<"STATUS "<<(found?"witness":timeoutFlag?"cutoff":"complete")<<" slack="<<slack<<" peak="<<peak<<" first="<<first.size()<<" nodes="<<nodes<<" probes="<<probes<<" tails="<<tailTests<<endl;
}
