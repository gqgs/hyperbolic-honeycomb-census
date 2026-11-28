// Upper-only experiment on actual table data. Trivial_search remains the independent enumerator.
#pragma GCC diagnostic push
#pragma GCC diagnostic ignored "-Wreturn-type"
#define main native_enumerator_main
#include "trivial_search.cpp"
#undef main
#pragma GCC diagnostic pop
#include <unordered_map>
#include <numeric>

using Assignment = array<Id, R>;
constexpr uint32_t allRows = (1u << R) - 1;

struct UpperSearch : Search {
    vector<Assignment> targets;
    uint64_t productTerms = 0, exactTerms = 0, splitNodes = 0, upperVisits = 0;
    uint64_t emptyTerms = 0, nonemptyTerms = 0, upperSum = 0, terminalMass = 0;
    uint64_t rejectedInstall = 0, pairExcluded = 0, branches = 0, localCalls = 0;
    uint64_t maxTerm = 0, residualBudget = 128;
    vector<uint64_t> terminalHistogram = vector<uint64_t>(32);

    void readTargets() {
        int n;
        cin >> n;
        if (!cin || n < 1) throw runtime_error("missing positive guide");
        targets.resize(n);
        for (auto& target : targets) for (int j=0; j<R; ++j) {
            int i; cin >> i;
            if (!cin || i<0 || i>=m || !(opts[i].rows >> j & 1))
                throw runtime_error("bad guide row assignment");
            target[j] = i;
        }
    }

    static int cappedMul(int x, int y, int cap) {
        return min<int64_t>(cap, int64_t(x)*y);
    }

    uint64_t strongProduct = 0, strongMatch = 0, strongCalls = 0, strongChartTests = 0;
    bool strong = false;
    bool sample=false;
    int largestProduct=0;
    void witness(const State &s,const vector<int>& keys,int product) {
        if (!sample || product<=largestProduct) return;
        largestProduct=product;
        vector<int> seed;
        for (int i:s.row) if (i!=none && find(seed.begin(),seed.end(),i)==seed.end()) seed.push_back(i);
        sort(seed.begin(),seed.end());
        cout<<"product_witness "<<product<<" seed";
        for(int i:seed) cout<<' '<<i;
        cout<<" rows";for(int j:keys) cout<<' '<<j;cout<<'\n';
    }

    // Conditional chart i restricts every row in its exact polygon closure.
    // Forget all higher-arity relations between the remaining unsigned choices.
    int conditionalUpper(const State& source, int expected) {
        const int cap=expected+1;
        vector<Assignment> consequences(m);
        vector<uint32_t> fills(m);
        array<vector<int>, R> possible;
        for (int i=0;i<m;++i) if(source.live.has(i) && !(opts[i].rows & source.covered)) {
            State branch=source;
            ++strongChartTests;
            if (!install(branch,i)) continue;
            fills[i]=branch.covered & ~source.covered;
            consequences[i]=branch.row;
            for (uint32_t r=opts[i].rows;r;r&=r-1) possible[__builtin_ctz(r)].push_back(i);
        }
        uint32_t remaining=allRows^source.covered, predicted=source.covered;
        array<uint32_t,R> determines{};
        for (uint32_t bits=remaining;bits;bits&=bits-1) {
            int j=__builtin_ctz(bits);
            if (possible[j].empty()) { ++strongProduct;return 0; }
            uint32_t determined=remaining;
            for (int i:possible[j]) determined &= fills[i];
            determines[j]=determined;
        }
        int product=1;
        vector<int> keyRows;
        // A row can determine another even if its own value was already determined.
        // In that case the transitive prediction incurs no new product factor.
        while (true) {
            uint32_t before=predicted;
            for (int j=0;j<R;++j) if ((predicted>>j)&1) predicted |=determines[j];
            if (predicted==allRows) { if(product<=expected) ++strongProduct;break; }
            if (before!=predicted) continue;
            int best=-1;
            for (int j=0;j<R;++j) if(!((predicted>>j)&1) &&
                    (best==-1 || possible[j].size()<possible[best].size() ||
                     (possible[j].size()==possible[best].size() &&
                      __builtin_popcount(determines[j]&~predicted) >
                      __builtin_popcount(determines[best]&~predicted)))) best=j;
            keyRows.push_back(best);
            product=cappedMul(product,possible[best].size(),cap);
            if (product>=cap) break;
            predicted |= determines[best];
        }
        if (predicted==allRows && product<cap) { witness(source,keyRows,product); return product; }
        if (!residualBudget) return cap;
        unsigned calls=0;
        auto count = [&](auto&& recurse, uint32_t assigned, const Assignment& values) -> int {
            if (assigned==allRows) return 1;
            if (++calls>residualBudget) return cap;
            vector<int> best;
            int bestMass=0;
            bool found=false;
            for (int r=0;r<R;++r) if (!(assigned>>r&1)) {
                vector<int> ok;
                int mass=0;
                for (int i:possible[r]) {
                    auto overlap=assigned & fills[i];
                    bool agrees=true;
                    for (uint32_t bs=overlap;bs;bs&=bs-1) {
                        int q=__builtin_ctz(bs);
                        if (values[q]!=consequences[i][q]) { agrees=false;break; }
                    }
                    if (agrees) {
                        ok.push_back(i);mass+=__builtin_popcount(fills[i]&~assigned);
                        if (found && ok.size()>best.size()) break;
                    }
                }
                if (!found || ok.size()<best.size() || (ok.size()==best.size() && mass>bestMass)) {
                    best.swap(ok);bestMass=mass;found=true;
                    if(best.empty()) break;
                }
            }
            int total=0;
            for (int i:best) {
                Assignment next=values;
                for(uint32_t bs=fills[i]&~assigned;bs;bs&=bs-1) {
                    int q=__builtin_ctz(bs);next[q]=consequences[i][q];
                }
                total+=recurse(recurse,assigned|fills[i],next);
                if(total>=cap) return cap;
            }
            return total;
        };
        int bound=count(count,source.covered,source.row);
        strongCalls+=calls;
        if(bound<cap) ++strongMatch;
        return bound;
    }

    bool upperTerminal(const State& s, int expected, bool record) {
        const int cap = expected+1;
        array<vector<int>,R> available;
        int prod = 1;
        for (int j=0;j<R;++j) if (!(s.covered>>j&1)) {
            for (int i : incident[j])
                if (s.live.has(i) && !(opts[i].rows & s.covered)) available[j].push_back(i);
            prod=cappedMul(prod,available[j].size(),cap);
        }
        int bound = prod;
        if (prod>expected && residualBudget) {
            unordered_map<uint32_t,int> memo;
            unsigned int calls=0;
            auto count = [&](auto&& recurse,uint32_t covered) -> int {
                if (covered==allRows) return 1;
                if (auto at=memo.find(covered);at!=memo.end()) return at->second;
                if (++calls > residualBudget) return cap;
                int best=-1, least=O+1;
                for (int j=0;j<R;++j) if (!(covered>>j&1)) {
                    int k=0;
                    for (int i:available[j]) k+=!(opts[i].rows&covered);
                    if (k<least) { best=j;least=k; }
                }
                int total=0;
                for (int i:available[best]) if (!(opts[i].rows & covered)) {
                    total+=recurse(recurse,covered|opts[i].rows);
                    if (total>=cap) {total=cap;break;}
                }
                memo.emplace(covered,total);
                return total;
            };
            bound=count(count,s.covered);
            if (record) localCalls+=calls;
        }
        bool viaStrong=false;
        if (strong && bound>expected) {
            bound=conditionalUpper(s,expected);
            viaStrong=bound<=expected;
        }
        if (bound<expected) throw runtime_error("positive guide exceeds computed upper bound");
        if (bound!=expected) return false;
        if (record) {
            if (!viaStrong) { prod==expected ? ++productTerms : ++exactTerms; }
            bound ? ++nonemptyTerms : ++emptyTerms;
            upperSum+=bound;maxTerm=max<uint64_t>(maxTerm,bound);
            terminalMass+=__builtin_popcount(allRows^s.covered);
            ++terminalHistogram[bound ? min(31,32-__builtin_clz(bound)) : 0];
        }
        return true;
    }

    void upperVisit(const State& s, const vector<int>& guides) {
        ++upperVisits;
        if (upperTerminal(s,guides.size(),true)) return;
        array<pair<int,int>,R> ranked{};
        int nr=0;
        for (int j=0;j<R;++j) if (!(s.covered>>j&1)) ranked[nr++]={s.live.count(rowBits[j]),j};
        sort(ranked.begin(),ranked.begin()+nr);
        int bestRow=-1,least=O+1,massBest=-1;
        vector<pair<int,State>> best;
        for (int k=0;k<nr;++k) {
            const int j=ranked[k].second;
            vector<pair<int,State>> viable;
            int mass=0;
            for(int i:incident[j]) if (s.live.has(i)) {
                State t=s;
                if (install(t,i)) {
                    mass+=__builtin_popcount(t.covered);
                    viable.emplace_back(i,move(t));
                    if ((int)viable.size()>least) break;
                }
            }
            if ((int)viable.size()<least || ((int)viable.size()==least && mass>massBest)) {
                least=viable.size();massBest=mass;bestRow=j;best.swap(viable);
                if (!least) break;
            }
        }
        ++splitNodes;
        pairExcluded+=incident[bestRow].size()-s.live.count(rowBits[bestRow]);
        rejectedInstall+=s.live.count(rowBits[bestRow])-best.size();
        branches+=best.size();
        vector<vector<int>> buckets(m);
        for (int id:guides) buckets[targets[id][bestRow]].push_back(id);
        unsigned int recovered=0;
        for (auto& [i,t]:best) {
            auto& ids=buckets[i];recovered+=ids.size();
            for (int id:ids) for (int j=0;j<R;++j)
                if (t.row[j]!=none && t.row[j]!=targets[id][j])
                    throw runtime_error("guide lost by polygon forcing");
            upperVisit(t,ids);
        }
        if(recovered!=guides.size()) throw runtime_error("guide lost by branch rejection");
    }

    void runUpper() {
        pairs();
        State root;
        for(int i=0;i<m;++i) if (!compat[i].has(i)) root.live.a[i/64]&=~(1ULL<<(i%64));
        vector<int> ids(targets.size());iota(ids.begin(),ids.end(),0);
        upperVisit(root,ids);
        if (upperSum!=targets.size()) throw runtime_error("root sum");
        cout<<"bound "<<upperSum<<" nodes "<<upperVisits<<" split "<<splitNodes
            <<" product "<<productTerms<<" residual "<<exactTerms<<" zeros "<<emptyTerms
            <<" positive_terms "<<nonemptyTerms<<" max_terminal "<<maxTerm<<" surviving_branches "<<branches
            <<" rejected_install "<<rejectedInstall<<" excluded_pairs "<<pairExcluded<<" residual_calls "<<localCalls
            <<" strong_product "<<strongProduct<<" strong_match "<<strongMatch<<" strong_recursive_calls "<<strongCalls<<" conditional_chart_tests "<<strongChartTests<<" terminal_remaining_rows "<<terminalMass<<" term_by_bits";
        for (int j=0;j<32;++j) if (terminalHistogram[j]) cout<<' '<<j<<'='<<terminalHistogram[j];
        cout<<'\n';
    }
};

int main(int argc,char** argv) {
    if (argc!=4) return 2;
    UpperSearch z;
    z.residualBudget=stoul(argv[1]);z.strong=stoi(argv[2]);z.sample=stoi(argv[3]);
    z.read();z.readTargets();z.runUpper();
}
