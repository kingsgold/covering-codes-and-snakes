// Check the proposed weighted support at every centre, without translations
// or precomputed incidence data. Validate the missed words against the prefix.
#include <array>
#include <string>
#include <set>
#include <algorithm>
#include <iostream>
using namespace std;
constexpr int N=1953125;
using W=array<int,9>;
W parse(string s){
    if(s.size()!=9)exit(3);
    W w;
    for(int i=0;i<9;++i){
        w[i]=s[i]-'0';if(w[i]<0||w[i]>4)exit(3);
    }
    return w;
}
int hit(const W &a,const W &b){
    int d=0;for(int j=0;j<9;++j)d+=a[j]!=b[j];
    return d<=4;
}
int main(){
    set<W> core,support;string s;
    for(int i=0;i<240;++i){
        if(!(cin>>s)||!core.insert(parse(s)).second)return 3;
    }
    array<W,40> pts;array<int,40> wt;
    int mass=0;
    for(int i=0;i<40;++i){
        if(!(cin>>s>>wt[i])||wt[i]<1||wt[i]>2)return 3;
        pts[i]=parse(s);if(!support.insert(pts[i]).second)return 3;
        for(auto c:core)if(hit(c,pts[i]))return 2;
        mass+=wt[i];
    }
    if(cin>>s)return 3;
    int cap=0,plain=0;array<int,81> hist{};
    for(int i=0;i<N;++i){
        W c;int a=i;
        for(int j=8;j>=0;--j){c[j]=a%5;a/=5;}
        int score=0,count=0;
        for(int j=0;j<40;++j){
            int h=hit(pts[j],c);score+=wt[j]*h;count+=h;
        }
        ++hist[score];cap=max(cap,score);plain=max(plain,count);
    }
    cout<<"{\"weight\":"<<mass<<",\"cap\":"<<cap<<",\"unweighted\":"<<plain<<",\"distribution\":[";
    for(int j=0;j<=cap;++j)cout<<(j?",":"")<<hist[j];
    cout<<"]}\n";
    return mass==50&&cap==8&&mass>6*cap?0:2;
}
