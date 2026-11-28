// Row hints for an independently replayed proof starting at the empty seed.
#define main original_selector_driver
#pragma GCC diagnostic push
#pragma GCC diagnostic ignored "-Wreturn-type"
#include "trivial_search.cpp"
#pragma GCC diagnostic pop
#undef main

struct RowHints : Search {
    uint64_t records=0, leaves=0, absent=0;
    FILE* tree;
    void byte(unsigned x) { if(x>255||fputc(int(x),tree)==EOF) throw runtime_error("row-hint output"); }
    void emit(const State& s){
        ++records;
        if(s.covered==(1u<<R)-1){byte(30);++leaves;return;}
        array<pair<int,int>,R> orderRows;
        int nr=0;
        for(int r=0;r<R;++r)if(!(s.covered>>r&1))
            orderRows[nr++]={s.live.count(rowBits[r]),r};
        sort(orderRows.begin(),orderRows.begin()+nr);
        int minSize=O+1,bestMass=-1,best=-1;
        vector<pair<unsigned,State>> chosen;
        for(int h=0;h<nr;++h){
            int r=orderRows[h].second,mass=0;
            vector<pair<unsigned,State>> can;
            if(incident[r].size()>63)throw runtime_error("row encoding");
            for(unsigned j=0;j<incident[r].size();++j){
                int i=incident[r][j];
                if(!s.live.has(i))continue;
                State next=s;
                if(install(next,i)){
                    mass+=__builtin_popcount(next.covered);
                    can.emplace_back(j,move(next));
                    if(int(can.size())>minSize)break;
                }
            }
            if(int(can.size())<minSize || (int(can.size())==minSize && mass>bestMass)){
                minSize=can.size();bestMass=mass;best=r;chosen.swap(can);
                if(!minSize)break;
            }
        }
        if(best<0)throw runtime_error("missing split");
        byte(best);
        uint64_t children=0;
        for(const auto& c:chosen)children|=uint64_t(1)<<c.first;
        for(size_t k=0;k<incident[best].size();k+=8)byte((children>>k)&255);
        absent+=incident[best].size()-chosen.size();
        for(auto& c:chosen)emit(c.second);
    }
};
int main(int argc,char** argv){
    if(argc!=2)return 2;
    RowHints s;s.read();s.pairs();State root;
    for(int i=0;i<s.m;++i)if(!s.compat[i].has(i)) root.live.a[i/64]&=~(1ULL<<(i%64));
    s.tree=fopen(argv[1],"wb");if(!s.tree)throw runtime_error("cannot create row-hint file");
    s.emit(root);if(fclose(s.tree))throw runtime_error("flush row hints");
    cerr<<"records "<<s.records<<" full "<<s.leaves<<" rejected branches "<<s.absent<<"\n";
}
