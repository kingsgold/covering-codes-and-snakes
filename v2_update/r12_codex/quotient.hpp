// Centres u + G t. The low seven digits of u and all of t are little endian.
#pragma once
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <fstream>
#include <string>
#include <vector>
#include <random>
#include <numeric>
#include <set>
#include <tuple>
using namespace std;
constexpr int N=78125;
using W=uint64_t;
using Row=array<int,3>;
const Row kernels[]={{71777,20174,62106},{20211,65656,19500},{59586,35031,19500},{36286,72631,19525}};
int plus5(int a,int b,int k=1){
    int c=0;for(int p=1;p<=25;p*=5)c+=p*((a/p+k*(b/p))%5);return c;
}
int scale7(int a,int k){
    int c=0;for(int p=1;p<N;p*=5)c+=p*((k*(a/p))%5);return c;
}
unsigned word3(string w){unsigned r=0;for(char c:w)r=r*8+(c-'0');return r;}
bool match5(unsigned z){return popcount((z|(z>>1)|(z>>2))&0x9249249u)<=5;}
struct Core{
    int id;
    vector<int> V;
    vector<string> H;
    vector<vector<int>> A;
    int sum[125][125],scale[5][8];
    string word(int i)const{
        int u=i%N,t=i/N;
        string w;
        for(int j=0,p=1;j<10;j++,p*=5){
            int v=u/p;
            for(int k=0,b=1;k<3;k++,b*=5)v+=t/b%5*(kernels[id][k]/p%5+(j==7+k));
            w+=char('0'+v%5);
        }
        return w;
    }
    Core(int idx):id(idx),A(N){
        for(int a=0;a<125;a++)for(int b=0;b<125;b++)sum[a][b]=plus5(a,b);
        vector<unsigned> C,X;
        for(int t=0;t<125;t++)C.push_back(word3(word(t*N)));
        for(int u=0;u<N;u++){
            unsigned x=word3(word(u));
            if(none_of(C.begin(),C.end(),[&](unsigned c){return match5(x^c);}))V.push_back(u);
        }
        cout<<"core "<<idx<<" cosets "<<V.size()<<" G";
        for(int i:{1,5,25})cout<<" "<<word(i*N);
        cout<<endl;
        assert(V.size()==8);
        for(int v:V)for(int t=0;t<125;t++){
            H.push_back(word(v+t*N));X.push_back(word3(H.back()));
        }
        for(int k=1;k<=4;k++)for(int j=0;j<8;j++){
            scale[k][j]=find(V.begin(),V.end(),scale7(V[j],k))-V.begin();
            assert(scale[k][j]<8);
        }
        int mx=0,cnt=0;
        for(int u=0;u<N;u++){
            unsigned c=word3(word(u));
            for(int j=0;j<1000;j++)if(match5(c^X[j]))A[u].push_back(j);
            mx=max<int>(mx,A[u].size());cnt+=A[u].size();
        }
        cout<<"total "<<cnt<<" max "<<mx<<endl;
    }
    int tr(int x,int t)const{return x/125*125+sum[x%125][t];}
    vector<int> missed(vector<int> const&ids)const{
        bool seen[1000]={};
        for(int i:ids)for(int j:A[i%N])seen[tr(j,i/N)]=true;
        vector<int> r;
        for(int j=0;j<1000;j++)if(!seen[j])r.push_back(j);
        return r;
    }
};
struct Mask{
    W a[4]{};
    void set(int j){a[j>>6]|=W(1)<<(j&63);}
    Mask operator-(Mask b)const{return {a[0]&~b.a[0],a[1]&~b.a[1],a[2]&~b.a[2],a[3]&~b.a[3]};}
    Mask operator&(Mask b)const{return {a[0]&b.a[0],a[1]&b.a[1],a[2]&b.a[2],a[3]&b.a[3]};}
    int wt()const{return popcount(a[0])+popcount(a[1])+popcount(a[2])+popcount(a[3]);}
    auto operator<=>(Mask const&)const=default;
};
constexpr Mask full={~W(0),~W(0),~W(0),255};
struct Space{
    const Core& C; int h;
    int f[1000],rep[200],move[25][200];
    vector<int>T;
    vector<pair<int,int>> rank;
    Space(const Core& D,int dir):C(D),h(dir){
        fill_n(f,1000,-1);int cnt=0;
        for(int j=0;j<1000;j++)if(f[j]<0){
            if(j<125)T.push_back(j);
            for(int a=0;a<5;a++)f[C.tr(j,plus5(0,h,a))]=cnt;
            rep[cnt++]=j;
        }
        assert(cnt==200 && T.size()==25);
        for(int i=0;i<25;i++)for(int j=0;j<200;j++)move[i][j]=f[C.tr(rep[j],T[i])];
        for(int i=1;i<N;i++)rank.emplace_back(-mask(i).wt(),i);
        sort(rank.begin(),rank.end());
    }
    Mask mask(int id)const{
        Mask m;
        for(int j:C.A[id%N])m.set(f[C.tr(j,id/N)]);
        return m;
    }
    vector<int> expand(vector<int>const&seeds)const{
        vector<int> ids;
        for(int i:seeds)for(int k=0;k<5;k++)ids.push_back(i%N+N*plus5(i/N,h,k));
        return ids;
    }
};
