// Build an oracle on the 200 lines. A full orbit of possible ball
// centres has constant score against any line-constant weighting.
#include "../r12_codex/quotient.hpp"
#include <cmath>
#include <queue>
using V = vector<int>;
struct Profile {unsigned char n,x[50];};
vector<Profile> pool;
extern "C" void init(){
    Core c(1); Space s(c,26);
    assert(pool.empty());
    ofstream out("scratch/lines.txt");
    int ids[]={4280,886555,711170,1726810,1178560,620691};
    for(int i:ids)out<<c.word(i)<<" ";
    out<<"\n";
    for(int i=0;i<200;i++){
        int a=s.rep[i];
        for(int j=0;j<5;j++)out<<c.H[c.tr(a,plus5(0,26,j))]<<" ";
        for(int id:ids){
            int hits=0;
            for(int x:c.A[id%N])hits+=(s.f[c.tr(x,id/N)]==i);
            out<<hits<<" ";
        }
        out<<"\n";
    }
    assert(out);
    pool.reserve(25*N);
    for(int t:s.T)for(int u=0;u<N;u++){
        Profile p{};for(int x:c.A[u])p.x[p.n++]=s.f[c.tr(x,t)];
        pool.push_back(p);
    }
}
// Most violated constraints, with the largest first. Only for discovery.
extern "C" int top(double *price,int k,double bound,int *rows,double *peak){
    priority_queue<pair<double,int>,vector<pair<double,int>>,greater<pair<double,int>>> q;
    double high=0;
    for(int i=0;i<int(pool.size());i++){
        const auto &p=pool[i];
        double v=0;
        for(int j=0;j<p.n;j++)v+=price[p.x[j]];
        high=max(high,v);
        if(v>bound){
            q.emplace(v,i);
            if(int(q.size())>k)q.pop();
            if(int(q.size())==k)bound=q.top().first;
        }
    }
    *peak=high;
    int n=q.size();fill_n(rows,200*n,0);
    while(!q.empty()){
        const auto &p=pool[q.top().second];q.pop();
        for(int j=0;j<p.n;j++)++rows[q.size()*200+p.x[j]];
    }
    return n;
}
