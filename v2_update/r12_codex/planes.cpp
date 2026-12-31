#include "quotient.hpp"
int dot(int x,int y){return (x%5*(y%5)+(x/5%5)*(y/5%5)+(x/25)*(y/25))%5;}
int main(){
    Core c(1);cout<<"residual";for(auto i:c.V)cout<<" "<<c.word(i);cout<<endl;
    for(int z=1;z<125;z++)if(z%5==1||z%25==5||z==25){
        vector<int> plane;
        int f[1000];
        for(int t=0;t<125;t++){
            if(!dot(z,t))plane.push_back(t);
            for(int j=0;j<8;j++)f[j*125+t]=5*j+dot(z,t);
        }
        int best=0;
        vector<int> seeds;
        for(int u=1;u<N;u++){
            W m=0;for(int x:c.A[u])m|=W(1)<<f[x];
            int w=popcount(m);
            if(w>best){best=w;seeds.clear();}
            if(w==best)seeds.push_back(u);
        }
        cout<<z<<" max "<<best<<" types "<<seeds.size()<<" e.g. "<<seeds[0]<<endl;
        if(best<38)continue;
        for(int u:seeds){
            vector<int>a;for(int i:plane)a.push_back(u+i*N);
            vector<int>H=c.missed(a);
            assert(int(H.size())==25*(40-best));
            if(H.empty()){
                for(int h:plane)if(h){
                    vector<int>b;
                    for(int t:plane){
                        bool add=true;for(int i:b)for(int k=0;k<5;k++)if(plus5(i/N,h,k)==t)add=false;
                        if(add)b.push_back(u+t*N);
                    }
                    assert(b.size()==5);
                    cout<<"SOLVED "<<1<<" "<<h;for(int i:b)cout<<" "<<i;cout<<" +"<<endl;return 0;
                }
            }
        }
    }
}
