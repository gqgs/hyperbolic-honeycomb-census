// Exact reversible polygon-chain search on the three 336-flag literal tables.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <iostream>
#include <stdexcept>
#include <utility>
#include <vector>

using namespace std;
using Id = uint16_t;
constexpr int F=336, R=30, O=528;
constexpr Id none=65535;
using Flags=array<Id,F>;

struct Option {
    uint32_t rows;
    vector<pair<int,int>> map;
};
constexpr int L=(O+63)/64;
struct Bits {
    array<uint64_t,L> a{};
    void add(int i) { a[i/64]|=1ULL<<(i%64); }
    bool has(int i) const { return a[i/64]>>(i%64)&1; }
    void intersect(const Bits& b) { for(int k=0;k<L;k++) a[k]&=b.a[k]; }
    int count(const Bits& b) const {
        int n=0; for(int k=0;k<L;k++) n+=__builtin_popcountll(a[k]&b.a[k]); return n;
    }
};
struct State {
    uint32_t covered=0;
    Flags next,prev;
    Bits live;
    array<Id,R> row;
    State() { live.a.fill(~0ULL); next.fill(none); prev.fill(none); row.fill(none); }
};
struct Search {
    int m;
    Flags s1,s2,s3,tag,order;
    vector<Option> opts;
    array<vector<int>,R> incident;
    array<array<Id,F>,F> chart;
    array<uint32_t,F> rowOf{};
    uint64_t nodes=0, forced=0, failed=0, wins=0;
    FILE* file=nullptr;
    bool usePairs=false;
    array<Bits,O> compat;
    array<Bits,R> rowBits;
    void read() {
        int nf,nr;
        if(!(cin>>nf>>nr>>m) || nf!=F || nr!=R || m>O) throw runtime_error("bad header");
        for(auto tab:{&s1,&s2,&s3,&tag,&order})
            for(auto& z:*tab) cin>>z;
        for(auto& row:chart) row.fill(none);
        opts.resize(m);
        for(int i=0;i<m;i++) {
            auto& o=opts[i];
            int n;
            cin>>o.rows>>n;
            for(int j=0;j<R;j++) if(o.rows>>j&1) { incident[j].push_back(i); rowBits[j].add(i); }
            for(int k=0;k<n;k++) {
                int x,y;
                cin>>x>>y;
                if(x<0 || y<0 || x>=F || y>=F || chart[x][y]!=none) throw runtime_error("flag/value does not fix one chart");
                chart[x][y]=i;
                o.map.emplace_back(x,y);
                rowOf[x]|=o.rows;
            }
        }
        // Certify the domain of every option is the disjoint union of its full row orbits.
        for(int x=0;x<F;x++) {
            uint32_t a=(1u<<R)-1;
            for(auto i:chart[x]) if(i!=none) a&=opts[i].rows;
            if(__builtin_popcount(a)!=1) throw runtime_error("ambiguous edge row");
            rowOf[x]=a;
            for(int i:incident[__builtin_ctz(a)]) {
                int count=0;
                for(auto [xx,y]:opts[i].map) count+=(xx==x);
                if(count!=1) throw runtime_error("chart missing a row flag");
            }
        }
        for(auto &o:opts) for(auto [x,y]:o.map) {
            if(!(o.rows&rowOf[x]) || chart[y][x]!=chart[x][y] || tag[x]!=tag[y])
                throw runtime_error("noninvolutive chart");
            if(s1[s1[x]]!=x || order[x]!=order[s1[x]] || order[y]!=order[x])
                throw runtime_error("rank-one involution/period input");
        }
    }
    bool install(State& s,int i) {
        const auto& o=opts[i];
        if(s.covered&o.rows) return s.row[__builtin_ctz(o.rows)]==i;
        if(usePairs) {
            if(!s.live.has(i)) return false;
            s.live.intersect(compat[i]);
        }
        s.covered|=o.rows;
        for(uint32_t bits=o.rows;bits;bits&=bits-1)
            s.row[__builtin_ctz(bits)]=i;
        for(auto [x,y]:o.map) {
            s.next[x]=s1[y];
            s.prev[s1[y]]=x;
        }
        for(auto [x,unused]:o.map) {
            int a=x, d=0, b=x;
            const int p=order[x];
            // The newly installed step lies in a closed cycle or a directed chain.
            while(s.prev[a]!=none && d<p) {
                a=s.prev[a]; ++d;
                if(a==x) break;
            }
            if(a==x && d>0) {
                if(p%d) return false;
                continue;
            }
            if(d>=p) return false;
            while(s.next[b]!=none && d<p) { b=s.next[b]; ++d; }
            if(d>=p) return false;
            if(d==p-1) {
                int j=chart[b][s1[a]];
                if(j==none) return false;
                ++forced;
                if(!install(s,j)) return false;
            }
        }
        return true;
    }
    void pairs() {
        uint64_t accepted=0;
        for(int i=0;i<m;i++) {
            State s;
            if(!install(s,i)) continue;
            for(int j=i;j<m;j++) {
                State t=s;
                if(install(t,j)) { compat[i].add(j); compat[j].add(i); ++accepted; }
            }
        }
        cerr<<"compatible unordered option pairs (including diagonal) "<<accepted<<"\n";
        usePairs=true;
        forced=0;
    }
    void accept(const State& s) {
        for(int x=0;x<F;x++) {
            const int y=s1[s.next[x]];
            auto end=[&](int z){return s1[s.next[z]];};
            if(end(y)!=x || tag[x]!=tag[y] || end(s2[x])!=s2[y] || end(s3[x])!=s3[y])
                throw runtime_error("wrong rank equation in full mask");
            int z=x;
            for(int j=0;j<order[x];j++) z=s.next[z];
            if(z!=x) throw runtime_error("wrong polygon in full mask");
        }
        for(Id i:s.row) { fputc(i&255,file); fputc(i>>8,file); }
        ++wins;
    }
    void visit(const State& s) {
        ++nodes;
        if(s.covered==(1u<<R)-1) { accept(s); return; }
        array<pair<int,int>,R> ranked{};
        int nr=0;
        for(int j=0;j<R;j++) if(!(s.covered>>j&1))
            ranked[nr++]={s.live.count(rowBits[j]),j};
        sort(ranked.begin(),ranked.begin()+nr);
        vector<State> best;
        int nbest=O+1, preferred=0, fan=0;
        for(int k=0;k<nr;k++) {
            const auto [size,j]=ranked[k];
            vector<State> viable;
            int mass=0;
            for(int i:incident[j]) if(s.live.has(i)) {
                State t=s;
                if(install(t,i)) {
                    mass+=__builtin_popcount(t.covered);
                    viable.push_back(t);
                    if((int)viable.size()>nbest) break;
                }
            }
            if(viable.empty()) { failed+=size; return; }
            if((int)viable.size()<nbest || ((int)viable.size()==nbest && mass>preferred)) {
                nbest=viable.size();
                preferred=mass;
                fan=size;
                best.swap(viable);
            }
        }
        failed+=fan-best.size();
        for(const State& t:best) visit(t);
    }
};
int main(int argc,char** argv) {
    if(argc!=2) return 2;
    Search z;
    z.read();
    z.file=fopen(argv[1],"wb");
    if(!z.file) throw runtime_error("cannot open mask stream");
    z.pairs();
    State start;
    for(int i=0;i<z.m;i++) if(!z.compat[i].has(i)) start.live.a[i/64]&=~(1ULL<<(i%64));
    z.visit(start);
    if(fclose(z.file)) throw runtime_error("mask output failed");
    cerr<<"nodes "<<z.nodes<<" rejected "<<z.failed<<" forced "<<z.forced<<" models "<<z.wins<<"\n";
}
