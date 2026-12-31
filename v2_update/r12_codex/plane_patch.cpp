#define PLANE_SEARCH
#include "patch.cpp"
int main(){
    Core c(1);
    for(auto [z,u]:vector<pair<int,int>>{{121,3915},{66,3790},{80,3860},{96,3985}}){
        vector<int>T;
        for(int i=0;i<125;i++)if((z%5*(i%5)+(z/5%5)*(i/5%5)+(z/25)*(i/25))%5==0)T.push_back(i);
        assert(T.size()==25);
        int h=T[1];Space s(c,h);
        vector<int>a;
        for(int i:T)if(i==s.rep[s.f[i]])a.push_back(u+N*i);
        assert(a.size()==5 && c.missed(s.expand(a)).size()==25);
        cout<<"plane "<<z<<" seed "<<u<<endl;
        if(Patch(s).search(a,4))break;
    }
}
