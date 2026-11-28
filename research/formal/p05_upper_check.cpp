// Standalone arithmetic checker for a positive row tree.  No search source,
// candidate markings, SAT implementation, or model count is linked.
#include <array>
#include <bitset>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
#ifndef UPPER_OPTION_COUNT
#define UPPER_OPTION_COUNT 528
#endif
constexpr int F=336,R=30,O=UPPER_OPTION_COUNT;
constexpr short no=-1;
using Mask=bitset<O>;
using Move=pair<short,short>;
struct State {
    Mask selected,forbidden;
    array<short,F> forward,inverse;
    State(){forward.fill(no);inverse.fill(no);}
};
struct Verifier {
    array<int,F> period;
    array<vector<int>,R> rows;
    array<vector<Move>,O> steps;
    array<Mask,R> rowSet;
    array<array<short,F>,F> chart;
    array<Mask,O> mismatch,pairConflict;
    Mask singles;
    vector<unsigned char> tree;
    size_t pos=0;
    uint64_t node=0,leaf=0,omitted=0,pairSkip=0,walkSkip=0,forces=0;
    void require(bool b,const char *s){if(!b)throw runtime_error(s);}
    void read(){
        int n,nr,nv;cin>>n>>nr>>nv;
        require(n==F && nr==R && nv==O,"incorrect table dimensions");
        for(int& p:period){cin>>p;require(2<=p && p<=6,"polygon period");}
        for(int r=0;r<R;r++){
            int count;cin>>count;require(0<count && count<=63,"row size");
            for(int j=0;j<count;j++){int i;cin>>i;require(0<=i && i<O && !rowSet[r].test(i),"row option");rows[r].push_back(i);rowSet[r].set(i);}
        }
        for(auto& a:chart)a.fill(no);
        array<bitset<F>,O> domains,images;
        for(int i=0;i<O;i++){
            int count;cin>>count;require(0<count && count<=F,"chart size");
            for(int j=0;j<count;j++){
                int x,y;cin>>x>>y;require(0<=x&&x<F&&0<=y&&y<F,"chart flag");
                require(!domains[i].test(x)&&!images[i].test(y)&&chart[x][y]==no,"chart lookup ambiguity");
                require(period[x]==period[y],"chart period");
                domains[i].set(x);images[i].set(y);chart[x][y]=i;steps[i].emplace_back(x,y);
            }
        }
        require(bool(cin),"truncated table");
        for(int i=0;i<O;i++)for(int j=0;j<i;j++){
            bool shared=(domains[i]&domains[j]).any();
            // Disjoint domains have disjoint images under all supplied charts.
            // Hence inverse[] below merely locates affected walks. It adds no pruning rule.
            require(shared || (images[i]&images[j]).none(),"overlapping images on disjoint charts");
            if(shared){mismatch[i].set(j);mismatch[j].set(i);}
        }
        for(int r=0;r<R;r++)for(int i:rows[r])for(int j:rows[r])
            require(i==j || mismatch[i].test(j),"row exclusivity without flag clash");
    }
    // Apply only a domain-conflict clause or the following partial polygon
    // clause: p-1 selected steps x -> ... -> y require the unique chart y -> x.
    // If it does not exist, those p-1 steps cannot all be selected.
    bool close(State& s,int i,const array<Mask,O>& disjoint){
        if(s.forbidden.test(i))return false;
        if(s.selected.test(i))return true;
        vector<int> work{i};
        for(size_t w=0;w<work.size();w++){
            int k=work[w];
            if(s.forbidden.test(k))return false;
            if(s.selected.test(k))continue;
            s.selected.set(k);s.forbidden|=disjoint[k];
            for(auto [x,y]:steps[k]){
                require(s.forward[x]==no&&s.inverse[y]==no,"inconsistent partial motion");
                s.forward[x]=y;s.inverse[y]=x;
            }
            bitset<F> starts;
            for(auto [x,_]:steps[k]){
                // Exactly the length-(p-1) walks containing one of the new arcs
                // can have become complete. A repeated start is checked once.
                int a=x;
                for(int j=0;j<period[x]-1 && a!=no;j++,a=s.inverse[a]){
                    if(starts.test(a))continue;
                    starts.set(a);
                    int z=a;
                    for(int step=1;step<period[a] && z!=no;step++)z=s.forward[z];
                    if(z==no)continue;
                    int must=chart[z][a];
                    if(must==no || s.forbidden.test(must))return false;
                    if(!s.selected.test(must)){work.push_back(must);++forces;}
                }
            }
        }
        return true;
    }
    void staticConflicts(){
        pairConflict=mismatch;
        for(int i=0;i<O;i++){
            State root;
            if(!close(root,i,mismatch)){singles.set(i);continue;}
            for(int j=i+1;j<O;j++)if(!pairConflict[i].test(j)){
                State pair=root;
                if(!close(pair,j,mismatch)){pairConflict[i].set(j);pairConflict[j].set(i);}
            }
        }
    }
    int byte(){require(pos<tree.size(),"unexpected end of tree");return tree[pos++];}
    uint64_t verify(const State& s,int depth){
        require(depth<=R,"too many positive splits");
        ++node;int r=byte();
        if(r==R){
            for(auto& row:rowSet)require((s.selected&row).count()==1,"terminal lacking a fixed option in every row");
            ++leaf;return 1;
        }
        require(0<=r && r<R,"bad row hint");
        uint64_t allowed=0;
        for(size_t j=0;j<rows[r].size();j+=8)allowed|=uint64_t(byte())<<j;
        require((allowed>>rows[r].size())==0,"out-of-range branch hint");
        uint64_t sum=0;
        for(size_t j=0;j<rows[r].size();j++){
            int i=rows[r][j];bool child=(allowed>>j)&1;
            if(!child)++omitted;
            if(s.forbidden.test(i)){
                require(!child,"advertised branch already violates a verified pair");++pairSkip;continue;
            }
            State t=s;
            bool consistent=close(t,i,pairConflict);
            if(!child){require(!consistent,"omitted branch has no certified contradiction");++walkSkip;continue;}
            require(consistent,"positive child already contradicts the geometric premises");
            uint64_t add=verify(t,depth+1);
            require(sum<=UINT64_MAX-add,"numerical upper sum overflow");sum+=add;
        }
        return sum;
    }
    void run(const string& path){
        ifstream file(path,ios::binary);require(bool(file),"cannot read certificate");
        tree.assign(istreambuf_iterator<char>(file),istreambuf_iterator<char>());
        staticConflicts();State root;root.forbidden=singles;
        auto count=verify(root,0);
        require(pos==tree.size(),"trailing unvalidated records");
        cout<<"upper "<<count<<" nodes "<<node<<" terminal "<<leaf<<" omitted "<<omitted
            <<" pair "<<pairSkip<<" walk "<<walkSkip<<" forced chart queries "<<forces<<"\n";
    }
};
int main(int argc,char** argv){
    if(argc!=2)return 2;
    try{Verifier v;v.read();v.run(argv[1]);return 0;}
    catch(const exception& e){cerr<<e.what()<<"\n";return 1;}
}
