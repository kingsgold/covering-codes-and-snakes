// Pairwise distances, independent of the project's neighbour-list validator.
#include <bit>
#include <cstdlib>
#include <iostream>
#include <vector>
using namespace std;
int main(int argc,char**argv){
    int n=atoi(argv[1]); char c;vector<unsigned>v{0};string alphabet="0123456789abcd";
    while(cin>>c){
        size_t a=alphabet.find(c);if(a>=size_t(n))return 3;
        v.push_back(v.back()^(1U<<a));
    }
    long long hist[15]={},edges=0;
    for(int i=0;i<int(v.size());i++)for(int j=0;j<i;j++){
        int d=popcount(v[i]^v[j]);
        if(i==j+1){if(d!=1)return 4;++edges;}
        else ++hist[d];
    }
    cout<<"{\"edges\":"<<edges<<",\"nonconsecutive_pairs_by_distance\":[";
    for(int j=0;j<=n;j++)cout<<(j?",":"")<<hist[j];
    cout<<"]}\n";
    return !edges||hist[0]||hist[1]?2:0;
}
