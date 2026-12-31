// Inverted triples on q5d. Form candidate masks directly in the residual
// cube of the first 16 choices, and restrict those masks recursively.
namespace tail {
using U=uint64_t;
int choose3[201],choose2[201];
struct Ball {U m;int id;};
vector<Ball> bag[13];
vector<int> offset,which;
vector<unsigned> seen;
unsigned epoch=0;
long long tests=0,children=0;
int points[60];
int ix(int a,int b,int c){return choose3[c]+choose2[b]+a;}
template<class F> void triples(F emit){
    for(int i=0;i<last[4];i++){
        int ar[12],n=0;
        for(int t=0;t<4;t++)for(U a=rows[i].m.a[t];a;a&=a-1)ar[n++]=t*64+countr_zero(a);
        for(int j=2;j<n;j++)for(int k=1;k<j;k++)for(int l=0;l<k;l++)emit(ix(ar[l],ar[k],ar[j]),i);
    }
}
void init(){
    for(int i=0;i<=200;i++){choose3[i]=i*(i-1)*(i-2)/6;choose2[i]=i*(i-1)/2;}
    offset.resize(choose3[200]+1);
    triples([](int x,int i){offset[x+1]++;});
    partial_sum(offset.begin(),offset.end(),offset.begin());
    vector<int> cur=offset;
    which.resize(offset.back());
    triples([&](int x,int i){which[cur[x]++]=i;});
    seen.resize(last[4]);
    cout<<"triple incidences "<<offset.back()<<endl;
}
bool dfs(U left,int k,int ceiling,State &s){
    if(!left){s.m={};show(s,21-k);return true;}
    int n=popcount(left);
    if(!k||n>k*ceiling)return false;
    int low=(n+k-1)/k;
    if(low<=3){
        // Try a row covering a chosen point. This branch has no score
        // cutoff. The input list does omit rows of total size below 3.
        U wanted[200]={};
        for(U a=left;a;a&=a-1)wanted[points[countr_zero(a)]]=U(1)<<countr_zero(a);
        for(int id:through[points[countr_zero(left)]]){
            U match=0;
            for(int b=0;b<4;b++)for(auto a=rows[id].m.a[b];a;a&=a-1)
                match|=wanted[b*64+countr_zero(a)];
            if(n-popcount(match)>ceiling*(k-1))continue;
            s.r[21-k]=id;
            if(dfs(left&~match,k-1,ceiling,s))return true;
        }
        return false;
    }
    for(int w=12;w>=low;w--)for(auto c:bag[w]){
        int g=popcount(left&c.m);
        if(g<low||g>ceiling)continue;
        s.r[21-k]=c.id;
        ++children;
        if(k==1&&g==n){s.m={};show(s,21);return true;}
        if(dfs(left&~c.m,k-1,g,s))return true;
    }
    return false;
}
bool attempt(State &s,int depth){
    ++epoch;tests++;
    int *ar=points,n=0;
    U bits[200]{};
    for(int t=0;t<4;t++)for(U a=s.m.a[t];a;a&=a-1){
        int x=countr_zero(a)+t*64;ar[n]=x;bits[x]=U(1)<<n++;
    }
    assert(0<n&&n<60);
    for(auto &z:bag)z.clear();
    int peak=0;
    for(int j=2;j<n;j++)for(int k=1;k<j;k++)for(int l=0;l<k;l++){
        int p=ix(ar[l],ar[k],ar[j]);
        for(int f=offset[p];f<offset[p+1];f++){
            int id=which[f];if(seen[id]==epoch)continue;
            seen[id]=epoch;
            auto v=s.m&rows[id].m;
            int w=v.wt();if(w<4)continue;
            U hit=0;
            for(int b=0;b<4;b++)for(auto x=v.a[b];x;x&=x-1)hit|=bits[b*64+countr_zero(x)];
            bag[w].push_back({hit,id});peak=max(peak,w);
        }
    }
    return dfs((U(1)<<n)-1,21-depth,peak,s);
}
}
