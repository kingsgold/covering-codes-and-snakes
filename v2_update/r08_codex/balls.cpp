// Independent checker. Generate exactly the words of each Hamming sphere
// by their increasing list of changed coordinates and nonzero substitutions.
// No quotient, generator, bit masks or solver output are needed.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <vector>
#include <set>
#include <string>
using namespace std;
int q,n,r,pw[16],base[16],id;
vector<uint8_t> best;
vector<uint16_t> countH;
vector<int> owner;
void visit(int x,int start,int d){
    best[x]=min<int>(best[x],d);
    ++countH[x];owner[x]=id;
    if(d==r)return;
    for(int j=start;j<n;++j)
        for(int a=0;a<q;++a)
            if(a!=base[j])visit(x+pw[j]*(a-base[j]),j+1,d+1);
}
int main(){
    int m;
    if(!(cin>>q>>n>>r>>m)||m<=0||m>10000||q<2||q>5||n<1||n>11||r<0||r>n)return 3;
    pw[0]=1;for(int i=1;i<=n;++i)pw[i]=pw[i-1]*q;
    int N=pw[n];
    best.assign(N,r+1);countH.resize(N);owner.resize(N);
    set<string> words;
    for(id=0;id<m;++id){
        string w;
        if(!(cin>>w)||int(w.size())!=n||!words.insert(w).second)return 3;
        int z=0;
        for(int j=0;j<n;++j){
            int b=w[n-1-j]-'0';
            if(b<0||b>=q)return 3;
            base[j]=b;z+=pw[j]*b;
        }
        visit(z,0,0);
    }
    string tail;if(cin>>tail)return 3;
    vector<int> hist(r+2),priv(m);
    int bad=-1;long long incidences=0;
    for(int x=0;x<N;++x){
        ++hist[best[x]];incidences+=countH[x];
        if(countH[x]==1)++priv[owner[x]];
        if(!countH[x]&&bad<0)bad=x;
    }
    cout<<"{\"size\":"<<m<<",\"space\":"<<N<<",\"hits\":"<<incidences<<",\"shells_and_misses\":[";
    for(int i=0;i<=r+1;++i)cout<<(i?",":"")<<hist[i];
    cout<<"],\"private_min\":"<<*min_element(priv.begin(),priv.end())<<",\"first_hole\":";
    if(bad<0)cout<<"null";
    else {cout<<'"';for(int j=n-1;j>=0;--j)cout<<bad/pw[j]%q;cout<<'"';}
    cout<<"}\n";
    return bad<0?0:2;
}
