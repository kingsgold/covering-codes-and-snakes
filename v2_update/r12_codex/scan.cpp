#include "quotient.hpp"
struct State{Mask left=full; array<int,6> ids{};};
void run(const Space&s,int take,int width,int seed){
    vector<Mask>M;vector<int>I;
    mt19937 rng(seed);
    int multi=0;
    for(int j=0;j<take;j++){
        int u=s.rank[j].second;
        for(int t:s.T){
            int id=u+N*t;
            M.push_back(s.mask(id));I.push_back(id);
        }
    }
    vector<State>S(1);
    cout<<"dir "<<s.C.id<<" "<<s.h<<" "<<s.C.word(s.h*N);
    for(int k=0;k<6;k++){
        int bound=200,total=0;
        vector<State>B[201];
        set<Mask> seen;
        for(auto&v:S)for(int j=0;j<(int)M.size();j+=k?1:25){
            Mask x=v.left-M[j];int w=x.wt();
            if(w>bound)continue;
            if(!k&&(I[j]>scale7(I[j],2)||I[j]>scale7(I[j],3)||I[j]>scale7(I[j],4)))continue;
            if(!seen.insert(x).second)continue;
            auto a=v.ids;a[k]=I[j];B[w].push_back({x,a});total++;
            if(total>=width)while(total-int(B[bound].size())>=width)total-=B[bound--].size();
        }
        S.clear();
        for(int w=0;w<=bound;w++){
            if(w==bound)shuffle(B[w].begin(),B[w].end(),rng);
            for(auto&b:B[w])if(int(S.size())<width)S.push_back(b);
        }
        assert(!S.empty());cout<<" "<<S.front().left.wt()<<"-"<<bound;
    }
    cout<<endl;
    if(S.front().left.wt()<=8){
        ofstream out("scratch/scan"+to_string(s.C.id)+"-"+to_string(s.h));
        for(auto&v:S){out<<v.left.wt();for(int i:v.ids)out<<" "<<i;out<<"\n";}
    }
}
int main(int argc,char**argv){
    for(int arg=4;arg<argc;arg++){
        Core c(stoi(argv[arg]));
        for(int h=1;h<125;h++)if(h%5==1||h%25==5||h==25)run(Space(c,h),stoi(argv[1]),stoi(argv[2]),stoi(argv[3])+h);
    }
}
