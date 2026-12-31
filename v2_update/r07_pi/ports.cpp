// Multi-cut search in a hypercube, not a fixed-order window search.
// Freeze old path fragments. Each cut face exposes ports demanding one new
// neighbour. Solve induced degree equations on the remaining small graph,
// and reconstruct the graph to reject disconnected cycles. Cloud CPU only.
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <random>
#include <string>
#include <vector>
using namespace std;
using V=vector<int>;
const string alphabet="0123456789abcdef";
using Clock=chrono::steady_clock;
mt19937 random_state(624);
int draw(int m){assert(m>0);return int(random_state()%m);}
int parity(int x){return __builtin_parity(x);}
V readpath(string file,int n){ifstream in(file);V v{0};char x;while(in>>x){int i=alphabet.find(x);assert(0<=i&&i<n);v.push_back(v.back()^(1<<i));}assert(v.size()>5);return v;}
string text(const V&v){string t;for(int i=1;i<(int)v.size();i++){int d=v[i]^v[i-1];assert(__builtin_popcount(d)==1);t+=alphabet[__builtin_ctz(d)];}return t;}
bool valid(const V&v,int n){V where(1<<n,-2);for(int i=0;i<(int)v.size();i++){
    int x=v[i];if(x<0||x>=(1<<n)||where[x]!=-2)return false;
    if(i&&__builtin_popcount(x^v[i-1])!=1)return false;
    for(int c=0;c<n;c++){int j=where[x^(1<<c)];if(j>=0&&j!=i-1)return false;}where[x]=i;
}return true;}
struct Stats {long long sampled=0,built=0,nodes=0,cuts=0,cycles=0,neutral=0,gains=0,forced=0;};
struct Node {
    int word,need=2,deg=0,nbr[14],lo=0,free=0,state=-1;
};
struct Search {
    int n,N,L=0,stamp=0,seal=-1;
    V v,pos,cnt,nohit,hot,seen,idx,drops,ports,mark,allow,sol;
    vector<Node> g;
    V stack,queue;
    int nc=0,cap[2]{},target[2]{},forced=-1,used=0,budget=0,newtail=-1;
    int orig[2]{};bool allow_tie=false;Stats stats;
    explicit Search(int dim):n(dim),N(1<<n),pos(N,-1),cnt(N),seen(N),idx(N,-1),mark(N),allow(N){}
    void reset(const V&p){
        v=p;L=v.size();assert(valid(v,n));fill(pos.begin(),pos.end(),-1);fill(cnt.begin(),cnt.end(),0);
        nohit.clear();hot.clear();
        for(int i=0;i<L;i++){int x=v[i];pos[x]=i;for(int c=0;c<n;c++)++cnt[x^(1<<c)];}
        if(seal>=0){
            assert(__builtin_popcount(v.front()^seal)==1&&__builtin_popcount(v.back()^seal)==1);
            for(int c=0;c<n;c++){
                int i=pos[seal^(1<<c)];assert(i==-1||i==0||i==L-1);
                ++cnt[seal^(1<<c)];
            }
            cnt[seal]+=32;
        }
        for(int x=0;x<N;x++)if(pos[x]<0){if(cnt[x]==0)nohit.push_back(x);if(cnt[x]>=1&&cnt[x]<=5)hot.push_back(x);}
    }
    // All candidates touching a non-port frozen point are forbidden. A
    // surviving component without a port can only be a disconnected cycle.
    bool prepare(vector<pair<int,int>> span,bool free_end,int required){
        sort(span.begin(),span.end());vector<pair<int,int>> block;
        for(auto [a,b]:span){a=max(a,2);b=min(b,L-(free_end?1:3));if(a>b)continue;
            if(!block.empty()&&block.back().second+3>=a)block.back().second=max(block.back().second,b);else block.emplace_back(a,b);
        }
        if(block.empty()||(free_end&&block.back().second!=L-1))return false;
        ++stamp;drops.clear();ports.clear();orig[0]=orig[1]=0;
        for(auto [a,b]:block){
            for(int i=a;i<=b;i++){drops.push_back(v[i]);mark[v[i]]=stamp;orig[parity(v[i])]++;}
            ports.push_back(v[a-1]);if(b<L-1)ports.push_back(v[b+1]);
        }
        if(drops.size()>210)return false;
        V cand=nohit;for(int x:nohit){seen[x]=stamp;allow[x]=0;}
        auto touch=[&](int x){for(int c=0;c<n;c++){
            int y=x^(1<<c);if(seen[y]!=stamp){seen[y]=stamp;allow[y]=0;cand.push_back(y);}++allow[y];
        }};
        for(int x:drops)touch(x);for(int x:ports)touch(x);
        for(auto &a:g)idx[a.word]=-1;
        g.clear();cap[0]=cap[1]=0;
        auto add=[&](int x,int need){Node z{};z.word=x;z.need=need;idx[x]=g.size();g.push_back(z);};
        for(int x:drops)add(x,2);
        for(int x:cand)if(pos[x]<0&&allow[x]==cnt[x])add(x,2);
        nc=g.size();if(nc>420)return false;
        if(required>=0&&idx[required]<0)return false;
        for(int x:ports)add(x,1);
        for(int i=0;i<(int)g.size();i++){
            auto &a=g[i];
            if(i<nc)cap[parity(a.word)]++;
            for(int j=0;j<n;j++){
                int k=idx[a.word^(1<<j)];
                if(k>=0&&(i<nc||k<nc))a.nbr[a.deg++]=k;
            }
            a.free=a.deg;
        }
        newtail=-1;
        if(free_end){
            // Enumerate endpoint choices here as samples, never as an exhaustive proof.
            V opts;for(int i=0;i<nc;i++)if(g[i].deg>0&&g[i].word!=v.back())opts.push_back(i);
            if(opts.empty())return false;
            newtail=opts[draw(opts.size())];g[newtail].need=1;
        }
        target[0]=orig[0];target[1]=orig[1];
        if(free_end&&parity(v.back())!=parity(g[newtail].word))target[parity(g[newtail].word)]++;
        else if(!allow_tie){target[0]++;target[1]++;}
        if(target[0]>cap[0]||target[1]>cap[1])return false;
        forced=required<0?-1:idx[required];++stats.built;return true;
    }
    bool push(int i,int s){
        Node&a=g[i];if(a.state!=-1)return a.state==s;
        a.state=s;stack.push_back(i);queue.push_back(i);
        if(!s&&i<nc)--cap[parity(a.word)];
        for(int j=0;j<a.deg;j++){int k=a.nbr[j];Node&b=g[k];--b.free;b.lo+=s;queue.push_back(k);}
        return true;
    }
    void undo(size_t count){
        queue.clear();
        while(stack.size()>count){int i=stack.back();stack.pop_back();Node&a=g[i];
            if(a.state==0&&i<nc)++cap[parity(a.word)];
            for(int j=0;j<a.deg;j++){auto &b=g[a.nbr[j]];++b.free;b.lo-=a.state;}
            a.state=-1;
        }
    }
    bool propagate(){
        while(!queue.empty()){
            int x=queue.back();queue.pop_back();Node&a=g[x];
            if(!a.state)continue;
            if(a.lo>a.need||a.lo+a.free<a.need){if(a.state==1)return false;push(x,0);continue;}
            if(a.state!=1||!a.free)continue;
            if(a.lo==a.need||a.lo+a.free==a.need){
                int choice=a.lo<a.need;
                for(int j=0;j<a.deg;j++){int k=a.nbr[j];if(g[k].state<0)push(k,choice);}
            }
        }
        for(int p=0;p<2;p++)if(cap[p]<target[p])return false;
        return true;
    }
    bool reconstruct(){
        int num=L-drops.size();int need[2]={target[0],target[1]};
        for(int i=0;i<nc;i++)if(g[i].state==1){--need[parity(g[i].word)];++num;}
        if(need[0]>0||need[1]>0)return false;
        if(num==L&&forced<0){bool diff=false;for(int i=drops.size();i<nc;i++)if(g[i].state==1)diff=true;if(!diff)return false;}
        auto chosen=[&](int x){int id=idx[x];if(id>=0)return g[id].state==1;return pos[x]>=0;};
        V path;int x=v.front(),prev=-1,tail=newtail>=0?g[newtail].word:v.back();
        path.reserve(num);
        for(int j=0;j<num;j++){
            path.push_back(x);int next=-1;
            for(int c=0;c<n;c++){int y=x^(1<<c);if(y==prev||!chosen(y))continue;if(next!=-1)return false;next=y;}
            if(x==tail){if(next!=-1||j+1!=num){++stats.cycles;return false;}break;}
            if(next==-1)return false;
            prev=x;x=next;
        }
        if(path.back()!=tail||!valid(path,n))return false;
        if(seal>=0){
            for(int i=1;i+1<num;i++)if(__builtin_popcount(path[i]^seal)<2)return false;
        }
        sol.swap(path);return true;
    }
    bool dfs(){
        if(++used>budget)return false;
        if(!propagate())return false;
        // Tight parity buckets cannot lose any further vertex.
        for(int p=0;p<2;p++)if(cap[p]==target[p]){
            for(int i=0;i<nc;i++)if(g[i].state<0&&parity(g[i].word)==p)push(i,1);
        }
        if(!queue.empty()&&!propagate())return false;
        int pivot=-1,score=1000;
        for(int i=(int)g.size()-1;i>=0;i--){auto &a=g[i];if(a.state!=1||a.free==0)continue;
            int cost=a.need-a.lo==1?a.free:(a.free*(a.free-1))/2;
            if(cost<score){score=cost;pivot=i;if(cost==2)break;}
        }
        if(pivot<0)return reconstruct();
        Node&a=g[pivot];int y=-1,rank=-1;
        for(int j=0;j<a.deg;j++){int b=a.nbr[j];if(g[b].state!=-1)continue;
            int val=6*g[b].lo+g[b].deg+draw(4);
            if(val>rank){rank=val;y=b;}
        }
        assert(y>=0);size_t old=stack.size();int first=(pos[g[y].word]>=0)^(draw(8)==0);
        for(int s:{first,1-first}){
            push(y,s);if(dfs())return true;undo(old);if(used>budget)break;
        }
        return false;
    }
    bool solve(int maxnodes){
        queue.clear();stack.clear();sol.clear();used=0;budget=maxnodes;
        for(int i=0;i<nc;i++)queue.push_back(i);
        for(int i=nc;i<int(g.size());i++)push(i,1);
        if(newtail>=0)push(newtail,1);
        if(forced>=0){push(forced,1);stats.forced++;}
        bool ok=dfs();stats.nodes+=used;if(used>budget)stats.cuts++;return ok;
    }
    bool sample(){
        stats.sampled++;int width=2+draw(14),mode=draw(seal>=0?8:10);bool tail=mode>=8;
        int req=-1;vector<pair<int,int>> gaps;
        allow_tie=draw(100)<3;
        if(mode<=6||mode==8){
            int x=hot[draw(hot.size())];if(draw(8)<7)req=x;
            for(int c=0;c<n;c++){
                int p=pos[x^(1<<c)];if(p<0)continue;
                gaps.emplace_back(p-draw(width),p+draw(width));
            }
        }else{
            int p=draw(L);int w=5+draw(24);gaps.emplace_back(p-w,p+w);
            for(int t=0;t<15;t++){
                int q=pos[v[p]^(1<<draw(n))^(1<<draw(n))];
                if(q>=0&&abs(p-q)>w+3){gaps.emplace_back(q-w,q+w);break;}
            }
        }
        if(tail)gaps.emplace_back(L-3-draw(34),L-1);
        if(!prepare(gaps,tail,req))return false;
        return solve(1000+(mode==7?24000:3000));
    }
};
int main(int argc,char**argv){
 int n=stoi(argv[1]);double timeLimit=stod(argv[3]);random_state.seed(stoul(argv[4]));
 // Positive recovery from a deliberately truncated textbook Q4 example.
 Search toy(4);toy.reset({0,1,3,7,6,14});bool recovered=false;
 assert(!valid(V{0,1,3,2},4));assert(!valid(V{0,1,0},4));
 for(int i=0;i<120&&!recovered;i++)
    if(toy.prepare({{2,5}},true,13)&&toy.solve(10000)&&toy.sol.size()==8)recovered=true;
 assert(recovered);cout<<"PORT_RECOVERY Q4=7 chord=reject repeat=reject"<<endl;
 Search state(n);V orig=readpath(argv[2],n);bool coil=argc>5&&string(argv[5])=="coil";
 if(coil){
    assert(orig.back()==orig.front());orig.pop_back();
    rotate(orig.begin(),orig.begin()+draw(orig.size()),orig.end());
    state.seal=orig.back();orig.pop_back();
 }
 V best=orig;state.reset(orig);
 auto ts=[&](){V out=best;if(coil){out.push_back(state.seal);out.push_back(best.front());}return text(out);};
 auto start=Clock::now();double next=0;int drift=0;
 for(long long iter=0;;iter++){
    if(iter%128==0){double elapsed=chrono::duration<double>(Clock::now()-start).count();
        if(elapsed>=next||elapsed>=timeLimit){auto s=state.stats;
            cout<<"PORT n="<<n<<" coil="<<coil<<" len="<<best.size()-1+2*coil<<" attempts="<<s.sampled<<" systems="<<s.built<<" forced="<<s.forced<<" nodes="<<s.nodes<<" cut="<<s.cuts<<" disconnected="<<s.cycles<<" neutral="<<s.neutral<<" gains="<<s.gains<<" sec="<<elapsed<<endl;
            next=elapsed+60;}
        if(elapsed>=timeLimit)break;
    }
    if(iter%401==0){V copy=drift>45?best:state.v;if(drift>45)drift=0;if(draw(2))reverse(copy.begin(),copy.end());state.reset(copy);}
    if(state.sample()){
        if(state.sol.size()>best.size()){
            best=state.sol;drift=0;++state.stats.gains;
            cout<<"GAIN n="<<n<<" coil="<<coil<<" length="<<best.size()-1+2*coil<<" ports="<<state.ports.size()<<" iter="<<iter<<endl;
            ofstream(string(coil?"cycle":"ports")+to_string(n)+".txt")<<ts()<<endl;
        }else{++state.stats.neutral;++drift;}
        state.reset(state.sol);
    }
 }
 assert(valid(best,n));cout<<(coil?"COIL ":"PATH ")<<n<<" "<<ts().size()<<" TS="<<ts()<<endl;
}
