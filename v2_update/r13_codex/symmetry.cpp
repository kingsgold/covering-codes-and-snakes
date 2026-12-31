// Order-four actions, using the two symmetries of the cross in the
// last affine chart of the generator. Up to seven orbits plus 1 centre.
#include "../r12_codex/quotient.hpp"
#include <map>
#include <unordered_set>
#include <unordered_map>
constexpr int M=N*125;
string apply_action(string x,int a){
    // Inputs in GF(5). Exchange the parameters u,v while fixing z=w+u,
    // or change the signs of u,v simultaneously while fixing z.
    const int T[]={0,2,1,3,5,4,9,8,7,6},U[]={0,1,2,3,9,6,5,7,8,4};
    if(a&4){
        auto t=x;
        for(int i=0;i<10;i++)x[i]=t[T[i]];
        x[1]='0'+(x[1]-'0')*2%5;
        x[2]='0'+(x[2]-'0')*3%5;
    }
    if(a&8){
        auto t=x;
        for(int i=0;i<10;i++)x[i]=t[U[i]];
        for(int i:{0,1,2,7,8})x[i]='0'+(5-(x[i]-'0'))%5;
    }
    for(char &k:x)k='0'+(k-'0')*(1<<(a%4))%5;
    return x;
}
int code(string x){int v=0;for(char a:x)v=5*v+a-'0';return v;}
struct Fold{
    int lo[3125],hi[3125];
    Fold(int a){
        for(int i=0;i<3125;i++){
            string x(10,'0');for(int j=0,t=i;j<5;j++,t/=5)x[9-j]+=t%5;
            lo[i]=code(apply_action(x,a));hi[i]=code(apply_action(x.substr(5)+"00000",a));
        }
    }
    int operator()(int x)const{return lo[x%3125]+hi[x/3125];}
};
struct Bits{
    W b[5]{};
    void put(int j){b[j/64]|=W(1)<<(j%64);}
    Bits operator-(const Bits &q)const{
        Bits r;for(int i=0;i<5;i++)r.b[i]=b[i]&~q.b[i];return r;
    }
    int wt()const{return popcount(b[0])+popcount(b[1])+popcount(b[2])+popcount(b[3])+popcount(b[4]);}
    bool operator==(const Bits&)const=default;
};
struct Hash{
    size_t operator()(const Bits &x)const{W h=0; for(W a:x.b)h=(h^a)*0x9e3779b97f4a7c15ULL;return h^(h>>30);}
};
struct Node{ Bits r;array<int,7> ids; };
struct Atom {Bits cover;int id;};
struct Sym{
    Core c{1};
    vector<Fold> ops;
    vector<int> back;
    vector<int> group;
    vector<Atom> b[51];
    int orb[1000];
    Bits all,less,tiny;
    Sym():back(M){
        for(int a=0;a<16;a++)ops.emplace_back(a);
        for(int t=0;t<125;t++){
            int x=code(c.word(t*N));
            for(int u=0;u<N;u++)back[code(c.word(u+t*N))]=u+t*N;
            for(auto &g:ops)assert(back.size()>unsigned(g(x)));
        }
        for(int t=0;t<125;t++)for(auto&g:ops)assert(back[g(code(c.word(t*N)))]%N==0);
    }
    int wt(Bits v){return 2*v.wt()+2*(v-less).wt()-(v-(v-tiny)).wt();}
    vector<int> expand(Node a,int len){
        vector<int>v;
        for(int j=0;j<len;j++)for(int k:group)v.push_back(back[ops[k](a.ids[j])]);
        return v;
    }
    void scan(vector<int> G,int width,int keep){
        group=G;
        cout<<"group";for(int j:G)cout<<" "<<j;cout<<flush;
        unordered_map<int,int> id;
        for(int j=0;j<1000;j++)id.emplace(code(c.H[j]),j);
        fill_n(orb,1000,-1);all={};less={};tiny={};
        int n=0;vector<int> costs;
        for(int j=0;j<1000;j++)if(orb[j]<0){
            set<int> image;
            for(int k:group)image.insert(id.at(ops[k](code(c.H[j]))));
            for(int h:image)orb[h]=n;
            costs.push_back(image.size());n++;
        }
        if(n>320){cout<<" >320 rows "<<n<<endl;return;}
        for(int j=0;j<n;j++){
            all.put(j);if(costs[j]<4)less.put(j);if(costs[j]==1)tiny.put(j);
        }
        assert(wt(all)==1000);
        for(auto &z:b)z.clear();
        int high=0;
        for(int i=0;i<M;i++){
            if(ops[G[1]](i)<=i||ops[G[2]](i)<=i||ops[G[3]](i)<=i)continue;
            int r=back[i],t=r/N;auto&a=c.A[r%N];
            if(a.size()<38)continue;
            Bits cover;
            for(int u:a)cover.put(orb[c.tr(u,t)]);
            int w=wt(cover)/4;high=max(high,w);
            if(w>=38)b[w].push_back({cover,i});
        }
        cout<<" rows "<<n<<" peak "<<high<<flush;
        vector<Atom>deck;
        for(int j=high;j>=38&&int(deck.size())<keep;j--)deck.insert(deck.end(),b[j].begin(),b[j].end());
        if(int(deck.size())>keep)deck.resize(keep);
        if(deck.empty()){cout<<" no rows over cutoff"<<endl;return;}
        vector<Node> q{{all,{}}};
        for(int depth=0;depth<7;depth++){
            unordered_set<Bits,Hash> seen;
            vector<Node> bucket[1001];int cap=1000,count=0;
            for(auto&a:q)for(auto&x:deck){
                Bits r=a.r-x.cover;
                int w=less.wt()?wt(r):4*r.wt();
                if(w>cap||!seen.insert(r).second)continue;
                Node u{r,a.ids};u.ids[depth]=x.id;bucket[w].push_back(u);count++;
                if(count>=width)while(count-int(bucket[cap].size())>=width)count-=bucket[cap--].size();
            }
            q.clear();
            for(int j=0;j<=cap;j++)for(auto&x:bucket[j])if(int(q.size())<width)q.push_back(x);
            assert(q.size());cout<<" "<<wt(q.front().r)<<flush;
        }
        cout<<endl;
        for(auto a:q){
            if(wt(a.r)>16)break;
            auto v=expand(a,7),H=c.missed(v);assert(int(H.size())==wt(a.r));
            vector<unsigned>x;for(int k:H)x.push_back(word3(c.H[k]));
            for(int i=0;i<M;i++){
                unsigned y=word3(c.word(i));
                if(all_of(x.begin(),x.end(),[&](unsigned p){return match5(p^y);})){
                    if(!x.empty())v.push_back(i);
                    assert(c.missed(v).empty());
                    cout<<"SOLVED 1 26 +";for(int j:v)cout<<" "<<j;cout<<endl;exit(0);
                }
            }
        }
    }
};
int main(int argc,char**argv){
    Sym g;
    for(int i:{1,5,9,13})g.scan({0,i,2,i+2},stoi(argv[1]),stoi(argv[2]));
    for(int i:{0,2})for(int j:{0,2})g.scan({0,4+i,8+j,12+(i^j)},stoi(argv[1]),stoi(argv[2]));
    for(int i:{4,8,12})g.scan({0,2,i,i+2},stoi(argv[1]),stoi(argv[2]));
}
