// Enumerate the entire cube via a separable min-distance transform. No
// knowledge of which centres form a subspace or of how they were found.
#include <algorithm>
#include <array>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
int main(){
    constexpr int N=9765625;
    vector<unsigned char>d(N,11);
    string a;int n=0;
    while(cin>>a){
        if(a.size()!=10||a.find_first_not_of("01234")!=string::npos)return 3;
        int u=0;for(char ch:a)u=5*u+ch-'0';
        if(!d[u])return 3;
        d[u]=0;n++;
    }
    if(!n||!cin.eof())return 3;
    for(int b=1;b<N;b*=5){
        for(int block=0;block<N;block+=5*b)for(int j=block;j<block+b;j++){
            unsigned char score=min({d[j],d[j+b],d[j+2*b],d[j+3*b],d[j+4*b]})+1;
            for(int i=0;i<5;i++)d[j+i*b]=min(d[j+i*b],score);
        }
    }
    int hist[11]={},count=0;
    cout<<"{\"size\":"<<n<<",\"holes\":[";
    for(int j=0;j<N;j++){
        if(d[j]>10)return 4;
        hist[d[j]]++;
        if(d[j]>5){
            if(count++)cout<<",";
            string w(10,'0');int t=j;
            for(int i=9;i>=0;i--){w[i]+=t%5;t/=5;}
            cout<<'"'<<w<<'"';
        }
    }
    cout<<"],\"distances\":[";
    for(int i=0;i<=10;i++)cout<<(i?",":"")<<hist[i];
    cout<<"]}\n";
    return count?2:0;
}
