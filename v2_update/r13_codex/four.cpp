// A necessary column bound followed by a bounded search for four
// completely free centres. First point is normalized by translation.
#include "../r12_codex/quotient.hpp"
struct Multi{Mask any,twice,third;};
struct Repair{
    const Space&s;
    vector<Multi> v;
    vector<pair<W,int>> cand[51];
    vector<int> picked;
    long long tries;
    int mx;
    Repair(const Space&sp):s(sp){
        v.reserve(25*N);
        for(int l=0;l<25;l++)for(auto &a:s.C.A){
            Multi m{};
            for(int x:a){
                int j=s.move[l][s.f[x]];
                W b=W(1)<<(j%64);
                if(m.twice.a[j/64]&b)m.third.set(j);
                if(m.any.a[j/64]&b)m.twice.set(j);
                m.any.set(j);
            }
            assert(!m.third.wt());
            v.push_back(m);
        }
    }
    int score(int j,Mask z)const{return (z&v[j].any).wt()+(z&v[j].twice).wt();}
    bool choose(W m,int k,int hi){
        if(!m)return true;
        int n=popcount(m);
        if(!k||n>k*hi||tries>=20000000)return false;
        int cut=(n+k-1)/k;
        for(int w=mx;w>=cut;w--)for(auto [mask,id]:cand[w]){
            if(++tries>20000000)return false;
            if(k==4&&find(s.T.begin(),s.T.end(),id/N)==s.T.end())continue;
            int hits=popcount(mask&m);
            if(hits>hi||hits<cut)continue;
            picked.push_back(id);
            if(choose(m&~mask,k-1,hits))return true;
            picked.pop_back();
        }
        return false;
    }
    bool test(vector<int>const&ids,int lines){
        Mask z=full;for(int id:ids)z=z-s.mask(id);
        assert(z.wt()==lines);
        int n=lines*5;mx=0;
        for(int j=0;j<int(v.size());j++)mx=max(mx,score(j,z));
        if(mx*4<n||n>60)return false;
        vector<int> remain=s.C.missed(s.expand(ids));
        assert(int(remain.size())==n);
        W mark[1000]={};
        for(int j=0;j<n;j++)mark[remain[j]]=W(1)<<j;
        for(auto &t:cand)t.clear();
        // Search only promising late columns to cap work on weak prefixes.
        int cut=max(1,n-3*mx);
        for(int j=0;j<int(v.size());j++){
            int w=score(j,z);
            if(w<max(cut,n/4-2))continue;
            for(int k=0;k<5;k++){
                int t=plus5(s.T[j/N],s.h,k);W m=0;
                for(int a:s.C.A[j%N])m|=mark[s.C.tr(a,t)];
                assert(popcount(m)==w);
                cand[w].emplace_back(m,t*N+j%N);
            }
        }
        tries=0;picked.clear();
        bool ok=choose((W(1)<<n)-1,4,mx);
        cout<<"attempt "<<s.h<<" holes "<<n<<" max "<<mx<<" checks "<<tries<<endl;
        if(ok){
            auto all=s.expand(ids);all.insert(all.end(),picked.begin(),picked.end());
            assert(s.C.missed(all).empty());
            cout<<"SOLVED 1 "<<s.h;for(int id:ids)cout<<" "<<id;
            cout<<" +";for(int id:picked)cout<<" "<<id;
            cout<<endl;
        }
        return ok;
    }
};
int main(int argc,char**argv){
    Core c(1);
    for(int a=1;a<argc;a++){
        int h=stoi(argv[a]);
        Space s(c,h);Repair r(s);
        ifstream in("scratch/five-"+to_string(h));assert(in);
        int m,seen=0,best=10000;
        while(in>>m){
            vector<int> ids(5);for(int&x:ids)in>>x;assert(in);
            if(r.test(ids,m))return 0;
            best=min(best,5*m-4*r.mx);++seen;
        }
        cout<<"dir "<<h<<" cases "<<seen<<" min_deficit "<<best<<endl;
    }
}
