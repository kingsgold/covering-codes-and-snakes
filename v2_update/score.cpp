// Independent maximum score calculation. No quotient. Visit every centre,
// compare the two 5-symbol halves with each weighted target word, and
// accumulate all columns of integer weights in parallel.
#include <array>
#include <algorithm>
#include <cassert>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
constexpr int W=48;
using Scores=array<int,W>;
int main(){
    int r,t;
    cin>>r>>t;assert(cin&&r>=1&&r<=1000&&t>=1&&t<=W);
    vector<Scores> val(r);
    vector<int> xs(r),ys(r);
    for(int i=0;i<r;i++){
        string s;cin>>s;
        assert(s.size()==10&&s.find_first_not_of("01234")==string::npos);
        xs[i]=stoi(s.substr(0,5),nullptr,5);
        ys[i]=stoi(s.substr(5),nullptr,5);
        for(int j=0;j<t;j++){
            cin>>val[i][j];assert(cin&&val[i][j]>=0&&val[i][j]<1000000);
        }
    }
    constexpr int n=3125;
    static unsigned char d[n][n];
    for(int u=0;u<n;u++)for(int v=0;v<n;v++)
        d[u][v]=(u%5!=v%5)+d[u/5][v/5];
    vector<unsigned char>lo(r*n),hi(r*n);
    for(int a=0;a<n;a++)for(int i=0;i<r;i++){
        lo[a*r+i]=d[a][ys[i]];
        hi[a*r+i]=5-d[a][xs[i]];
    }
    Scores peak{},mult{};
    array<long long,W> sum{};
    int visited=0;
    for(int a=0;a<n;a++)for(int b=0;b<n;b++){
        Scores box{};
        const auto *f=&hi[r*a],*g=&lo[r*b];
        for(int i=0;i<r;i++)if(f[i]>=g[i]){
            for(int j=0;j<W;j++)box[j]+=val[i][j];
        }
        for(int j=0;j<t;j++){
            sum[j]+=box[j];
            if(box[j]>peak[j])peak[j]=box[j],mult[j]=0;
            if(box[j]==peak[j])mult[j]++;
        }
        visited++;
    }
    cout<<visited<<"\n";
    for(int j=0;j<t;j++)cout<<peak[j]<<" "<<mult[j]<<" "<<sum[j]<<"\n";
}
