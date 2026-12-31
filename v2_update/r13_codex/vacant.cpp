// Search through components of the cube outside the closed neighbourhood.
// Force an entire induced detour and release the conflicting path pieces.
#define main old_entry
#include "../r07_pi/ports.cpp"
#undef main
#include <map>
struct Detour:Search{
    using Search::Search;
    V fringe;
    vector<V> border;
    void init(const V&p){
        reset(p);
        border.assign(N,{});fringe.clear();
        map<int,int>hist;
        V visited(N);
        for(int x:nohit){
            for(int j=0;j<n;j++){
                int y=x^(1<<j);
                if(cnt[y]&&cnt[y]<=6)border[x].push_back(y);
            }
            if(border[x].size())fringe.push_back(x);
            if(visited[x])continue;
            V q{x};visited[x]=1;
            for(int i=0;i<int(q.size());i++)for(int j=0;j<n;j++){
                int y=q[i]^(1<<j);
                if(!cnt[y]&&!visited[y])q.push_back(y),visited[y]=1;
            }
            ++hist[q.size()];
        }
        cout<<"vacant "<<nohit.size()<<" fringe "<<fringe.size()<<" components";
        for(auto [x,k]:hist)cout<<" "<<x<<"x"<<k;
        cout<<endl;
    }
    bool experiment(int iter){
        int x=fringe[draw(fringe.size())];
        auto pick=[&](int y){
            int b=border[y][draw(border[y].size())];
            for(int j=0;j<draw(6);j++){
                int t=border[y][draw(border[y].size())];
                if(cnt[t]<cnt[b])b=t;
            }
            return b;
        };
        V e{pick(x),x};
        int hops=draw(8);
        auto compatible=[&](int y){
            for(int i=0;i+1<int(e.size());i++)if(__builtin_popcount(y^e[i])<2)return false;
            return true;
        };
        for(int k=0;k<hops;k++){
            V choices;
            for(int j=0;j<n;j++){
                int y=e.back()^(1<<j);
                if(!cnt[y]&&compatible(y)&&!border[y].empty())choices.push_back(y);
            }
            if(choices.empty())break;
            e.push_back(choices[draw(choices.size())]);
        }
        for(int j=0;j<10;j++){
            int y=pick(e.back());
            if(compatible(y)){e.push_back(y);break;}
        }
        if(!cnt[e.back()])return false;
        vector<pair<int,int>> cuts;
        int w=2+draw(15);bool end=draw(9)==0;
        if(end)cuts.emplace_back(L-1-draw(18),L-1);
        for(int h:{e.front(),e.back()})for(int j=0;j<n;j++){
            int k=pos[h^(1<<j)];
            if(k>=0)cuts.emplace_back(k-draw(w),k+draw(w));
        }
        if(draw(3)==0){
            int y=e[draw(e.size())]^(1<<draw(n));
            for(int j=0;j<n;j++){
                int k=pos[y^(1<<j)];
                if(k>=0)cuts.emplace_back(k-draw(w),k+draw(w));
            }
        }
        ++stats.sampled;
        if(!prepare(cuts,end,-1))return false;
        for(int h:e)if(idx[h]<0||idx[h]>=nc)return false;
        if(end){
            g[newtail].need=2;newtail=idx[e.back()];g[newtail].need=1;
            target[0]=orig[0];target[1]=orig[1];
            if(parity(e.back())!=parity(v.back()))++target[parity(e.back())];
            else ++target[0],++target[1];
        }
        queue.clear();stack.clear();sol.clear();used=0;budget=2000;
        for(int i=0;i<nc;i++)queue.push_back(i);
        for(int i=nc;i<int(g.size());i++)push(i,1);
        for(int h:e)push(idx[h],1);
        ++stats.forced;
        bool ok=dfs();stats.nodes+=used;stats.cuts+=used>budget;
        return ok;
    }
};
int main(int argc,char**argv){
    random_state.seed(stoi(argv[1]));
    int n=stoi(argv[2]),count=stoi(argv[3]);
    V path=readpath(argv[4],n);
    Detour solver(n);
    for(int dir=0;dir<2;dir++){
        solver.init(path);if(solver.fringe.empty())return 0;
        for(int i=0;i<count;i++)if(solver.experiment(i)){
            assert(valid(solver.sol,n)&&solver.sol.size()>path.size());
            cout<<"SOLVED "<<n<<" "<<solver.sol.size()-1<<" attempt "<<i<<endl;
            ofstream out("scratch/vacant-"+to_string(n)+".txt");out<<text(solver.sol)<<endl;assert(out);
            return 0;
        }
        reverse(path.begin(),path.end());
    }
    auto t=solver.stats;cout<<"trials "<<t.sampled<<" forced "<<t.forced<<" nodes "<<t.nodes<<" capped "<<t.cuts<<endl;
}
