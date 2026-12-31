// Redraw two tails and the middle layer junction together. Internal frozen
// fragments have two ports. Optional vertices have degree 2 except a pair
// of proposed endpoints. Reassemble from scratch, rejecting detached cycles.
#define main ports_old_entry
#include "../r07_pi/ports.cpp"
#undef main
struct Joint:Search{
    int e1,e2,goal,oldlen;
    vector<int> options;
    int mid=0;
    Joint(int n): Search(n) {}
    void reload(const V &path){
        reset(path);
        oldlen=L;
        for(int i=1;i<L;i++) if((v[i]^v[i-1])==(1<<(n-1)))mid=i;
    }
    bool build(vector<pair<int,int>> cuts){
        sort(cuts.begin(),cuts.end());
        vector<pair<int,int>> spans;
        for(auto [a,b]:cuts){
            a=max(a,0);b=min(b,L-1);
            if(a>b)continue;
            if(!spans.empty()&&spans.back().second+3>=a)spans.back().second=max(spans.back().second,b);
            else spans.emplace_back(a,b);
        }
        ++stamp;drops.clear();ports.clear();orig[0]=orig[1]=0;
        for(auto [a,b]:spans){
            for(int i=a;i<=b;i++){drops.push_back(v[i]);orig[parity(v[i])]++;}
            if(a)ports.push_back(v[a-1]);
            if(b<L-1)ports.push_back(v[b+1]);
        }
        if(drops.size()>235)return false;
        V cand=nohit;
        for(int x:nohit){seen[x]=stamp;allow[x]=0;}
        for(const auto& part:{&drops,&ports})for(int x:*part)for(int c=0;c<n;c++){
            int y=x^(1<<c);
            if(seen[y]!=stamp){seen[y]=stamp;allow[y]=0;cand.push_back(y);}
            allow[y]++;
        }
        for(auto&a:g)idx[a.word]=-1;
        g.clear();cap[0]=cap[1]=0;
        auto insert=[&](int x,int d){idx[x]=g.size();Node z;z.word=x;z.need=d;g.push_back(z);};
        for(int x:drops)insert(x,2);
        for(int x:cand)if(pos[x]<0&&cnt[x]==allow[x])insert(x,2);
        nc=g.size();
        for(int x:ports)insert(x,1);
        options.clear();
        for(int i=0;i<int(g.size());i++){
            auto &a=g[i];
            if(i<nc)cap[parity(a.word)]++;
            for(int j=0;j<n;j++){
                int k=idx[a.word^(1<<j)];
                if(k>=0&&(i<nc||k<nc))a.nbr[a.deg++]=k;
            }
            a.free=a.deg;
            if(i<nc&&a.deg)options.push_back(i);
        }
        ++stats.built;return true;
    }
    bool finish(){
        int size=L-int(drops.size());
        for(int i=0;i<nc;i++)size+=g[i].state==1;
        if(size<goal)return false;
        auto has=[&](int x){return idx[x]<0?pos[x]>=0:g[idx[x]].state==1;};
        int x=g[e1].word,end=g[e2].word,prev=-1;
        V p;
        while(x!=-1&&int(p.size())<=size){
            p.push_back(x);
            int next=-1;
            for(int c=0;c<n;c++){
                int y=x^(1<<c);if(y==prev||!has(y))continue;
                if(next>=0)return false;
                next=y;
            }
            prev=x;x=next;
        }
        if(int(p.size())!=size||p.back()!=end){++stats.cycles;return false;}
        assert(valid(p,n));sol.swap(p);return true;
    }
    bool go(){
        if(++used>budget)return false;
        if(!propagate())return false;
        for(int p=0;p<2;p++)if(cap[p]==target[p]){
            for(int i=0;i<nc;i++)if(g[i].state<0&&parity(g[i].word)==p)push(i,1);
        }
        if(!queue.empty()&&!propagate())return false;
        int pivot=-1,best=1000;
        for(int i=int(g.size())-1;i>=0;i--)if(g[i].state==1&&g[i].free){
            auto&a=g[i];
            int ways=a.need-a.lo==1?a.free:a.free*(a.free-1)/2;
            if(ways<best){pivot=i;best=ways;if(best<=2)break;}
        }
        if(pivot<0)return finish();
        int y=-1,priority=-1;auto &a=g[pivot];
        for(int i=0;i<a.deg;i++)if(g[a.nbr[i]].state<0){
            int b=a.nbr[i],w=g[b].lo*16+g[b].deg+draw(4);
            if(w>priority){priority=w;y=b;}
        }
        assert(y>=0);
        auto mark=stack.size();
        int first=(pos[g[y].word]>=0)^(draw(6)==0);
        for(int s:{first,1-first}){
            push(y,s);
            if(go())return true;
            undo(mark);if(used>budget)break;
        }
        return false;
    }
    bool tryends(int i,int j,int limit,int gain){
        if(i<0||j<0||i==j)return false;
        int a=parity(g[i].word),b=parity(g[j].word);
        int need=L+gain;
        if((need%2)!=(a==b))need++;
        for(int p=0;p<2;p++){
            target[p]=orig[p]+need/2+(p==a&&p==b)-L/2-(L%2&&p==parity(v.front()));
            if(target[p]>cap[p])return false;
        }
        goal=need;e1=i;e2=j;g[i].need=g[j].need=1;
        used=0;budget=limit;
        for(int k=0;k<nc;k++)queue.push_back(k);
        for(int k=nc;k<int(g.size());k++)push(k,1);
        push(i,1);push(j,1);++stats.sampled;
        bool found=go();stats.nodes+=used;stats.cuts+=used>budget;
        undo(0);g[i].need=g[j].need=2;
        return found;
    }
    bool attempt(int iter){
        int l=1+draw(19),r=1+draw(19),w=3+draw(32);
        vector<pair<int,int>> cuts={{0,l-1},{L-r,L-1},{mid-draw(w)-1,mid+draw(w)}};
        int mode=draw(6);
        V favored;
        if(mode>0){
            int z=mode<=2?draw(2)?draw(24):L-1-draw(24):mid+draw(58)-29;
            int x=v[z]^(1<<draw(n));
            if(mode==5)x^=1<<draw(n);
            int width=2+draw(10);
            for(int j=0;j<(mode>=4?2:1);j++){
                int y=x^(j<<(n-1));favored.push_back(y);
                if(pos[y]>=0)cuts.emplace_back(pos[y]-draw(width),pos[y]+draw(width));
                for(int k=0;k<n;k++){
                    int a=pos[y^(1<<k)];
                    if(a>=0)cuts.emplace_back(a-draw(width),a+draw(width));
                }
            }
        }
        if(!build(cuts)||options.size()<2)return false;
        int start=idx[v.front()],end=idx[v.back()];
        if(mode>=3&&tryends(start,end,1400,1))return true;
        for(int rep=0;rep<6;rep++){
            int i=options[draw(options.size())],j=options[draw(options.size())];
            if(rep<2&&!favored.empty()&&idx[favored[0]]>=0&&idx[favored[0]]<nc)i=idx[favored[0]];
            if(rep==0||rep==2)j=start;
            if(rep==1||rep==3)j=end;
            if(tryends(i,j,650,1))return true;
        }
        return false;
    }
};
#ifndef main_end
#define main_end main
#endif
int main_end(int argc,char**argv){
    random_state.seed(stoi(argv[1]));int count=stoi(argv[2]),n=stoi(argv[3]);
    Joint s(n);s.reload(readpath(argv[4],n));
    cout<<"base "<<s.L-1<<" mid "<<s.mid<<endl;
    for(int w:{4,8,12,16,20,24,28}){
        int mid=s.mid;assert(s.build({{0,w-1},{s.L-w,s.L-1},{mid-w,mid+w-1}}));
        int x=s.idx[s.v.front()],y=s.idx[s.v.back()];
        assert(s.tryends(x,y,100000,0));
        cout<<"width "<<w<<" dropped "<<s.drops.size()<<" live "<<s.nc<<" recovery "<<s.sol.size()-1<<endl;
        if(int(s.sol.size())>s.L)goto winner;
        for(int i:s.options)for(int j:s.options)if(i<j&&s.tryends(i,j,3500,1))goto winner;
    }
    for(int i=0;i<count;i++)if(s.attempt(i))goto winner;
    cout<<"done "<<s.stats.sampled<<" nodes "<<s.stats.nodes<<" capped "<<s.stats.cuts<<endl;
    return 0;
winner:
    assert(valid(s.sol,n)&&int(s.sol.size())>s.L);
    cout<<"SOLVED "<<n<<" "<<s.sol.size()-1<<" attempts "<<s.stats.sampled<<endl;
    ofstream f("scratch/winner"+to_string(n)+".txt");f<<text(s.sol)<<endl;assert(f);
    return 0;
}
