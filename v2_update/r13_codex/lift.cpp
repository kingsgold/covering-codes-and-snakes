// Place two projected Q13 snakes on different d levels. Change both
// c-crossings and expose additional ports near a proposed d bridge.
#define main_end endpoints_main
#include "ends.cpp"
struct Lift:Joint{
    int seam[2],hinge;
    Lift():Joint(14){}
    void put(V u,V t,bool rev,bool turn,int coord=12){
        if(turn)reverse(u.begin(),u.end()),reverse(t.begin(),t.end());
        if(rev)reverse(t.begin(),t.end());
        for(int &x:t)x^=8192+(1<<coord);
        v=u;hinge=u.size();v.insert(v.end(),t.begin(),t.end());
        L=v.size();
        fill(pos.begin(),pos.end(),-1);fill(cnt.begin(),cnt.end(),0);
        nohit.clear();
        seam[0]=seam[1]=-1;
        for(int i=0;i<L;i++){
            int x=v[i];assert(pos[x]<0);
            pos[x]=i;
            if(i&&i!=hinge&&(x^v[i-1])==(1<<coord))seam[i>=hinge]=i;
            for(int j=0;j<n;j++)cnt[x^(1<<j)]++;
        }
        for(int x=0;x<N;x++)if(pos[x]==-1&&!cnt[x])nohit.push_back(x);
        int chords=0;
        for(int i=0;i<hinge;i++)chords+=pos[v[i]^8192]>=0;
        cout<<"placed "<<L<<" reverse "<<rev<<" turn "<<turn<<" conflicts "<<chords<<" ends "<<__builtin_popcount(v[hinge]^v[hinge-1])<<" hinge "<<hinge<<endl;
        for(int j:{hinge-1,hinge}){
            int y=v[j]^8192;cout<<"project "<<j;
            for(int k=0;k<14;k++)if(pos[y^(1<<k)]>=0)cout<<" "<<pos[y^(1<<k)];
            cout<<endl;
        }
        assert(chords==2);
    }
    bool search(int iter){
        vector<pair<int,int>> cuts;
        // One seam is kept, the opposite one is removed.
        int change=draw(2),p=seam[change],w=4+draw(14);
        cuts.emplace_back(p-1-draw(w),p+draw(w));
        int s=seam[1-change];
        if(draw(4)==0)cuts.emplace_back(s-1-draw(6),s+draw(6));
        int a=draw(7)+1,b=draw(7)+1;
        cuts.emplace_back(0,a-1);cuts.emplace_back(L-b,L-1);
        int l=1+draw(32),r=1+draw(32);
        if(draw(3)==0)l=1+draw(5);
        if(draw(3)==0)r=1+draw(5);
        cuts.emplace_back(hinge-l,hinge+r-1);
        int j=draw(2)?hinge+draw(min(r,10)):hinge-1-draw(min(l,10));
        int x=v[j]^8192;
        if(draw(3)==0)x^=1<<draw(13);
        int width=2+draw(12);
        if(draw(5)){
            for(int bit=0;bit<n;bit++){
                int k=pos[x^(1<<bit)];
                if(k>=0)cuts.emplace_back(k-draw(width),k+draw(width));
            }
        }
        if(!build(cuts))return false;
        int i=idx[v.front()],k=idx[v.back()];
        int gain=5872-L;
        if(tryends(i,k,3000,gain))return true;
        if(!options.empty()&&draw(2)){
            int h=options[draw(options.size())];
            if(draw(2))i=h;else k=h;
            if(tryends(i,k,1500,gain))return true;
        }
        return false;
    }
};
int main(int argc,char**argv){
    random_state.seed(stoi(argv[1]));int count=stoi(argv[2]);
    for(int x=3;x<argc;x++){
        V v=readpath(argv[x],13);assert(valid(v,13));
        for(int mode:{1,3,0,2}){
            Lift a;a.put(v,v,mode&1,mode&2);
            for(int i=0;i<count;i++)if(a.search(i)){
                assert(valid(a.sol,14)&&a.sol.size()>=5872);
                cout<<"SOLVED "<<mode<<" edges "<<a.sol.size()-1<<" attempt "<<i<<endl;
                ofstream f("scratch/lift.txt");f<<text(a.sol)<<endl;assert(f);return 0;
            }
            cout<<"built "<<a.stats.built<<" nodes "<<a.stats.nodes<<" cuts "<<a.stats.cuts<<endl;
        }
    }
}
