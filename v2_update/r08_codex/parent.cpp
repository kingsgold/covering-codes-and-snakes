// Reconstruct each GF(4) parent from its systematic frame and read the
// proposed twofold points. Compute distances symbol by symbol. For the
// first parent, check private multiplicities on the full physical space.
#include <array>
#include <cassert>
#include <iostream>
#include <vector>
#include <algorithm>
#include <string>
#include <numeric>
using namespace std;
constexpr int N=1<<20, Q=1<<14;
int times4(int a,int x){
    int out=0;
    for(int i=0;i<20;i+=2){
        int v=(x>>i)&3,r=(a&1)?v:0;
        if(a&2)r^=((v<<1)^((v&2)?7:0));
        out|=r<<i;
    }
    return out;
}
int dist(int a,int b){
    int d=0;
    for(int j=0;j<10;++j){d+=a%4!=b%4;a/=4;b/=4;}
    return d;
}
int readword(){
    string s;cin>>s;assert(s.size()==10);
    int u=0;for(auto it=s.rbegin();it!=s.rend();++it){
        assert('0'<=*it&&*it<='3');u=4*u+*it-'0';
    }
    return u;
}
int main(){
    vector<int> E;
    for(int i=0;i<N;++i)if(dist(0,i)<=4)E.push_back(i);
    assert(E.size()==20686);
    vector<int> cap(193),one(65);
    int pmin=N,pmax=0;
    for(int row=0;row<98;++row){
        int v,x,y,z;
        if(!(cin>>v>>x>>y>>z))return 3;
        assert(v>0&&v<Q&&x>=0&&x<Q&&y>=0&&y<Q&&z>=0&&z<Q);
        int w=readword(),a=readword(),b=readword(),p;cin>>p;
        vector<int> C,H,matches;vector<unsigned char> hits(N);
        for(int r=0;r<4;++r)for(int j=0;j<64;++j){
            int h=times4(j%4,x)^times4((j>>2)%4,y)^times4(j>>4,z)^(j*Q);
            if(!r)H.push_back(h);
            int t=times4(r,v)^h;
            C.push_back(t);if(dist(t,w)<=4)matches.push_back(t);
            if(r)for(int e:E)++hits[e^t];
        }
        sort(matches.begin(),matches.end());
        vector<int> target{min(a,b),max(a,b)};
        if(a==b||matches!=target||*min_element(hits.begin(),hits.end())==0)return 2;
        int priv=0;for(int e:E)priv+=hits[v^e]==1;
        if(priv!=p||!p)return 2;
        pmin=min(pmin,p);pmax=max(pmax,p);
        if(row)continue;
        vector<vector<int>> score(3,vector<int>(N));
        for(int r=0;r<3;++r){
            int t=times4(r+1,v);
            for(int e:E)if(hits[t^e]==1)for(int u:E)++score[r][t^e^u];
        }
        // H acts by translation. Every orbit of possible new centres has
        // one representative with zero last three coordinates.
        for(int t=0;t<Q;++t){
            vector<int> all;
            if(t==v||t==times4(2,v)||t==times4(3,v))continue;
            for(int r=0;r<3;++r){
                vector<int> sub;
                for(int h:H)sub.push_back(score[r][h^t]);
                sort(sub.rbegin(),sub.rend());
                int s=0;for(int k=1;k<=64;++k)one[k]=max(one[k],s+=sub[k-1]);
                all.insert(all.end(),sub.begin(),sub.end());
            }
            sort(all.rbegin(),all.rend());
            int s=0;for(int k=1;k<=192;++k)cap[k]=max(cap[k],s+=all[k-1]);
        }
    }
    string extra;assert(!(cin>>extra));
    cout<<"{\"parents\":98,\"pair_count\":98,\"private_range\":["<<pmin<<","<<pmax<<"]";
    for(auto name:{"arbitrary","single"}){
        auto &arr=(name[0]=='a'?cap:one);
        cout<<",\""<<name<<"\":[";
        for(unsigned i=1;i<arr.size();++i){
            cout<<(i==1?"":",")<<arr[i];
            if(i*472<=(i-1)*arr[i])break;
        }
        cout<<"]";
    }
    cout<<"}\n";
}
