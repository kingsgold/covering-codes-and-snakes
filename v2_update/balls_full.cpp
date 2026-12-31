// Independent enumeration of exact shells by changing strictly increasing
// coordinate indices. Here the first letter, not the last, is least significant.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
int q,n,r,k,power[12],digit[11];
vector<unsigned char> dist;
vector<int> weights;
long long incidences=0;
void shell(int first,int index,int depth,int w) {
    if(w) weights[index]+=w;
    else if(dist[index]>depth) dist[index]=depth;
    ++incidences;
    if(depth==r) return;
    for(int j=first;j<n;j++) for(int d=0;d<q;d++) if(d!=digit[j])
        shell(j+1,index+(d-digit[j])*power[j],depth+1,w);
}
int main(int argc,char** argv){
    bool dual=argc==2 && string(argv[1])=="dual";
    if(!(cin>>q>>n>>r>>k)||q<4||q>5||n<9||n>11||r<1||r>=n||k<=0) return 3;
    power[0]=1;
    for(int j=1;j<=n;j++) power[j]=q*power[j-1];
    int N=power[n],cap=0;
    if(dual){if(!(cin>>cap))return 3;weights.resize(N);}
    else dist.resize(N,r+1);
    for(int i=0;i<k;i++){
        string row;int w=0,base=0;
        if(!(cin>>row)||int(row.size())!=n) return 3;
        for(int j=0;j<n;j++){
            digit[j]=row[j]-'0';if(digit[j]<0||digit[j]>=q)return 3;
            base+=digit[j]*power[j];
        }
        if(dual&&(!(cin>>w)||w<1||w>10000))return 3;
        if(!dual&&!dist[base])return 3;
        shell(0,base,0,w);
    }
    string extra;if(cin>>extra)return 3;
    if(dual){
        int peak=*max_element(weights.begin(),weights.end());
        cout<<peak<<' '<<count(weights.begin(),weights.end(),peak)<<'\n';
        return peak>cap?2:0;
    }
    vector<int> hist(r+2);for(int v:dist)hist[v]++;
    for(int a:hist)cout<<a<<' ';
    cout<<incidences<<'\n';
    return hist.back()?2:0;
}
