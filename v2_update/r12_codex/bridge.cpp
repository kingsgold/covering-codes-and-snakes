// Use the degree propagation engine, but choose conflict clusters in the
// projected cube. Include every cut forced by a prospective replacement.
#define main prior_ports_entry
#include "../r07_pi/ports.cpp"
#undef main
#include <map>
struct Bridge : Search {
    V joints, pool, far;
    vector<V> conflict;
    Bridge(int n):Search(n),conflict(1<<n){}
    void refresh(V const&path){
        reset(path);
        joints={0,L-1};pool.clear();far.clear();
        for(int i=1;i<L;i++)if((v[i]^v[i-1])>=(1<<(n-2)))joints.push_back(i);
        for(int x:hot){
            V&a=conflict[x];a.clear();int dist=L;
            for(int k=0;k<n;k++){
                int j=pos[x^(1<<k)];if(j<0)continue;
                for(int h:joints)dist=min(dist,abs(j-h));
                a.push_back(j);
            }
            if(dist<=85)pool.push_back(x);
            if(dist>85 && a.size()<=4)far.push_back(x);
        }
    }
    bool splice(int mode){
        bool end=mode==2;
        int x=mode==4&&!far.empty()?far[draw(far.size())]:pool[draw(pool.size())];
        int w=2+draw(13);
        vector<pair<int,int>> holes;
        auto window=[&](int p,int r){holes.emplace_back(p-draw(r),p+draw(r));};
        auto add=[&](int z){for(int p:conflict[z])window(p,w);};
        add(x);
        if(mode==0||mode==3){
            // Include the neighbouring changes in another layer or nearby face.
            V y;
            for(int c=0;c<n;c++){
                int z=x^(1<<c);
                if(pos[z]<0&&cnt[z]>0&&cnt[z]<=5)y.push_back(z);
                if(mode==3)for(int d=0;d<c;d++){
                    int u=z^(1<<d);
                    if(pos[u]<0&&cnt[u]>0&&cnt[u]<=4)y.push_back(u);
                }
            }
            if(!y.empty())add(y[draw(y.size())]);
        }
        if(mode==1){
            for(int h:joints)if(h>0&&h<L-1&&draw(2))window(h,5+draw(25));
        }
        if(end)holes.emplace_back(L-2-draw(25),L-1);
        if(mode==5){
            int c=n-1-draw(2);
            for(int i:conflict[x])for(int j=0;j<n;j++){
                int z=pos[v[i]^(1<<c)^(1<<j)];
                if(z>=0&&draw(3)==0)window(z,w);
            }
        }
        ++stats.sampled;
        allow_tie=!end&&draw(10)==0;
        if(!prepare(holes,end,draw(6)?x:-1))return false;
        if(end){
            // Try endpoints of the opposite colour for an odd length gain.
            g[newtail].need=2;
            V opts;
            for(int j=0;j<nc;j++)if(g[j].deg>0&&parity(g[j].word)!=parity(v.back())&&
                (pos[g[j].word]<0 || pos[g[j].word]>=L-34))opts.push_back(j);
            if(opts.empty())return false;
            newtail=opts[draw(opts.size())];g[newtail].need=1;
            target[0]=orig[0];target[1]=orig[1];target[parity(g[newtail].word)]++;
        }
        return solve(1500);
    }
};
int main(int argc,char**argv){
    random_state.seed(stoul(argv[1]));int n=stoi(argv[2]),iters=stoi(argv[3]);
    Bridge b(n);
    V orig=readpath(argv[4],n),best=orig;
    b.refresh(best);
    cout<<"start "<<n<<" "<<best.size()-1<<" pool "<<b.pool.size()<<" far "<<b.far.size()<<endl;
    int drift=0;
    for(int i=0;i<iters;i++){
        if(i%3000==0){
            V v=drift>24?best:b.v;
            if(drift>24)drift=0;
            if(draw(2))reverse(v.begin(),v.end());
            b.refresh(v);
        }
        int mode=draw(6);
        if(b.splice(mode)){
            assert(valid(b.sol,n)&&b.sol.size()>=b.v.size());
            if(b.sol.size()>best.size()){
                best=b.sol;drift=0;++b.stats.gains;
                cout<<"gain "<<i<<" mode "<<mode<<" length "<<best.size()-1<<endl;
                ofstream f("scratch/witness"+to_string(n)+".txt");f<<text(best)<<endl;assert(f.good());
                break;
            }
            ++b.stats.neutral;++drift;
            b.refresh(b.sol);
        }
    }
    Stats s=b.stats;
    cout<<"done "<<s.sampled<<" built "<<s.built<<" neutral "<<s.neutral<<" cuts "<<s.cuts<<" gains "<<s.gains<<endl;
}
