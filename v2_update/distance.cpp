// Compute every distance by successively allowing one more coordinate to change.
#include <algorithm>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
int main() {
    int q,n,r,k;
    if (!(cin>>q>>n>>r>>k) || q<4 || q>5 || n<9 || n>11 || r<1 || r>=n || k<1) return 3;
    int N=1;
    for(int i=0;i<n;i++) N*=q;
    vector<unsigned char> d(N,n+1);
    for(int i=0;i<k;i++) {
        string w; if(!(cin>>w) || int(w.size())!=n) return 3;
        int v=0;
        for(char a:w){if(a<'0'||a>='0'+q) return 3; v=q*v+(a-'0');}
        if(!d[v]) return 3;
        d[v]=0;
    }
    string extra; if(cin>>extra) return 3;
    for(int s=1;s<N;s*=q) for(int b=0;b<N;b+=q*s) for(int i=b;i<b+s;i++) {
        int best=n+1;
        for(int j=i;j<i+q*s;j+=s) best=min(best,int(d[j]));
        for(int j=i;j<i+q*s;j+=s) if(d[j]>best+1) d[j]=best+1;
    }
    vector<int> hist(r+2);
    for(auto z:d) hist[min(int(z),r+1)]++;
    for(int z:hist) cout<<z<<' ';
    cout<<'\n';
    if(hist.back()<=1000) for(int i=0;i<N;i++) if(d[i]>r) {
        string x(n,'0');int z=i;
        for(int t=n-1;t>=0;t--){x[t]+=z%q;z/=q;}
        cout<<x<<'\n';
    }
    return hist.back()?2:0;
}
