// Dual calculation, restricted to representatives with the first digit 0.
// For each weighted word enumerate the centres of that form in its ball.
// Weight tables must be independently checked invariant under the step.
#include <iostream>
#include <cassert>
#include <vector>
using namespace std;
const int M=1953125;
int number,cols,x[10];
vector<int> score;
void scatter(int*row,int k,int left,int v){
    if(!left||k==10){
        for(int i=k;i<10;i++)v=5*v+x[i];
        auto p=score.data()+v*cols;
        for(int j=0;j<cols;j++)p[j]+=row[j];
        return;
    }
    for(int a=0;a<5;a++)scatter(row,k+1,left-(a!=x[k]),v*5+a);
}
int main(){
    cin>>number>>cols;
    assert(cin&&number>0&&number<=1000&&cols>0&&cols<=48);
    score.resize(M*cols);
    for(int t=0;t<number;t++){
        string str;cin>>str;
        assert(str.size()==10);
        for(int i=0;i<10;i++){x[i]=str[i]-'0';assert(x[i]>=0&&x[i]<5);}
        vector<int> row(cols);for(int &v:row){cin>>v;assert(cin&&v>=0&&v<1000000);}
        scatter(row.data(),1,5-(x[0]!=0),0);
    }
    cout<<M*5<<"\n";
    for(int j=0;j<cols;j++){
        int best=0,count=0;long long sum=0;
        for(int k=j;k<(int)score.size();k+=cols){
            if(score[k]>best)best=score[k],count=0;
            if(score[k]==best)count++;
            sum+=score[k];
        }
        cout<<best<<" "<<count*5<<" "<<sum*5<<"\n";
    }
}
