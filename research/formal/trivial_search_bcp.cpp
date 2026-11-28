// Counts the option-only universal formula emitted from Tables.lean.
// Each branch splits one required row. Trail reasons always cite a real input clause.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>

using namespace std;

// Exact component-wise #DPLL for small conditioned option formulas.
// Variable names are normalized inside components; model multiplicities survive relabeling.
#include <numeric>
#include <fstream>
#include <unordered_map>
#include <string>

struct ResidualCounter {
    using Formula=vector<vector<int>>;
    unordered_map<string,uint64_t> cache;
    uint64_t calls=0, hits=0, products=0, countBranches=0, totalRootRows=0;
    void normalize(Formula& f) {
        for(auto& row:f) sort(row.begin(),row.end());
        sort(f.begin(),f.end());
        f.erase(unique(f.begin(),f.end()),f.end());
    }
    string key(int nv,const Formula& f) {
        string s(1,char(nv));
        for(const auto& r:f) {
            for(int l:r) s.push_back(char(l+1));
            s.push_back(0);
        }
        return s;
    }
    uint64_t count(int nv,Formula f) {
        ++calls;
        if(nv>60) throw runtime_error("residual counter width");
        vector<int> val(nv,-1);
        bool changed=true;
        while(changed) {
            changed=false;
            Formula next;
            for(auto& row:f) {
                vector<int> rem;bool sat=false;
                for(int l:row) {
                    int v=val[l/2];
                    if(v<0) rem.push_back(l);
                    else if(v==(l&1)) {sat=true;break;}
                }
                if(sat) continue;
                if(rem.empty()) return 0;
                if(rem.size()==1) {
                    int q=rem[0];val[q/2]=q&1;changed=true;
                } else next.push_back(move(rem));
            }
            f.swap(next);
        }
        vector<int> parent(nv),count(nv);
        iota(parent.begin(),parent.end(),0);
        auto root=[&](int i) {while(parent[i]!=i) {parent[i]=parent[parent[i]];i=parent[i];}return i;};
        for(const auto& row:f) {
            int v=row[0]/2;
            for(int l:row) {++count[l/2];int a=root(v),b=root(l/2);parent[b]=a;}
        }
        uint64_t scale=1;
        vector<vector<int>> names(nv);
        vector<int> pos(nv);
        for(int i=0;i<nv;++i) if(val[i]<0) {
            if(!count[i]) scale*=2;
            else {auto& group=names[root(i)];pos[i]=group.size();group.push_back(i);}
        }
        vector<Formula> comps(nv);
        for(auto& row:f) {
            int r=root(row[0]/2);
            for(int& l:row) l=2*pos[l/2]+(l&1);
            comps[r].push_back(move(row));
        }
        unsigned used=0;
        for(int i=0;i<nv;++i) if(!names[i].empty()) {
            ++used;
            auto& part=comps[i];normalize(part);
            auto k=key(names[i].size(),part);
            auto it=cache.find(k);
            if(it!=cache.end()) {scale*=it->second;++hits;continue;}
            ++countBranches;
            // Split on the most frequent variable in the actual component.
            vector<int> occ(names[i].size());
            for(const auto& row:part) for(int l:row) occ[l/2]+=93/int(row.size())+1;
            int v=max_element(occ.begin(),occ.end())-occ.begin();
            size_t n=names[i].size();
            part.push_back({2*v});
            uint64_t no=this->count(n,part);
            part.back()[0]=2*v+1;
            uint64_t yes=this->count(n,move(part));
            scale*=no+yes;
            if(cache.size()<300000) cache.emplace(move(k),no+yes);
        }
        if(used>1) ++products;
        return scale;
    }
};

struct Counter {
    ofstream rupFile, treeFile;
    uint64_t treeCount=0;
    int lastTree=-1;
    bool exportProof=false;
    static void put(ostream& out, uint32_t n) {
        while(n>=128) {out.put(char((n&127)|128));n>>=7;}
        out.put(char(n));
    }
    static void sequence(ostream& out,const vector<int>& values) {
        put(out,values.size());for(int x:values) put(out,x);
    }
    void openProof(const string& prefix) {
        rupFile.open(prefix+".rup",ios::binary);treeFile.open(prefix+".tree",ios::binary);
        if(!rupFile || !treeFile) throw runtime_error("cannot create replay records");
        rupFile<<"CRUP1";treeFile<<"CROW1";exportProof=true;
    }
    void emitSeed(unsigned tag) {
        lastTree=treeCount++;
        vector<int> seed;
        for(int i=0;i<n;++i) if(value[i]==1 && reason[i]<0) seed.push_back(i);
        put(treeFile,tag);sequence(treeFile,seed);
    }
    void emitLeaf() {
        emitSeed(0);
        vector<int> picked;
        for(int i=0;i<n;++i) if(value[i]==1) picked.push_back(i);
        put(treeFile,picked.size());
        for(int i:picked) {put(treeFile,i);put(treeFile,chartFact(i)+1);}
    }
    void emitSplit(int j,const vector<int>& good,const vector<int>& bad) {
        emitSeed(1);put(treeFile,j);
        for(int i:rows[j]) {
            if(good[i]>=0) {put(treeFile,1);put(treeFile,good[i]);}
            else if(bad[i]>=0) {put(treeFile,0);put(treeFile,bad[i]);}
            else {
                if(value[i]!=0) throw runtime_error("unaccounted row alternative");
                int fact=chartFact(i);
                if(fact<0) throw runtime_error("negative explicit decision");
                put(treeFile,0);put(treeFile,fact);
            }
        }
    }

    bool dictionary=false;
    vector<vector<int>> support, certRows;
    vector<int> explained, certificateId;
    vector<char> supported;
    unordered_map<string,int> dictionaryIndex;
    uint64_t baseDictionary=0, dictionaryHints=0, dictionaryUses=0, dictionaryLiterals=0;
    uint64_t leafImplications=0, rowImplications=0;
    string encodeRow(const vector<int>& row) const {
        string key;key.reserve(2*row.size());
        for(int v:row) {key.push_back(v>>8);key.push_back(v&255);}
        return key;
    }
    int introduce(vector<int> row,const vector<int>& reasons,bool base=false) {
        sort(row.begin(),row.end());row.erase(unique(row.begin(),row.end()),row.end());
        auto key=encodeRow(row);
        auto it=dictionaryIndex.find(key);++dictionaryUses;
        if(it!=dictionaryIndex.end()) return it->second;
        if(!base) {
            vector<int> certificate;
            vector<int> phase(n,-1);
            for(int l:row) phase[l/2]=1-(l&1);
            bool done=false;
            for(int j:reasons) {
                int missing=-1;bool sat=false;
                for(int l:certRows.at(j)) {
                    if(phase[l/2]==(l&1)) {sat=true;break;}
                    if(phase[l/2]<0) {
                        if(missing>=0) throw runtime_error("shared implication not RUP-unit");
                        missing=l;
                    }
                }
                if(sat) continue;
                ++dictionaryHints;
                if(exportProof) certificate.push_back(j);
                if(missing<0) {done=true;break;}
                phase[missing/2]=missing&1;
            }
            if(!done) throw runtime_error("shared chart implication has no conflict");
            dictionaryLiterals+=row.size();
            if(exportProof) {sequence(rupFile,row);sequence(rupFile,certificate);}
        }
        int id=certRows.size();dictionaryIndex.emplace(move(key),id);certRows.push_back(move(row));
        return id;
    }
    void prepareDictionary() {
        support.resize(n);supported.assign(n,false);explained.assign(n,-2);
        for(auto& row:cnf) certificateId.push_back(introduce(row,{},true));
        baseDictionary=certRows.size();
    }
    const vector<int>& decisionsFor(int v) {
        if(supported[v]) return support[v];
        auto &out=support[v];out.clear();
        int r=reason[v];
        if(r<0) {
            if(value[v]!=1) throw runtime_error("non-positive explicit row choice");
            out.push_back(2*v);
        } else {
            for(int l:cnf[r]) if(l/2!=v) {
                const auto &a=decisionsFor(l/2);
                out.insert(out.end(),a.begin(),a.end());
            }
            sort(out.begin(),out.end());out.erase(unique(out.begin(),out.end()),out.end());
        }
        supported[v]=1;
        return out;
    }
    int chartFact(int v) {
        if(reason[v]<0) return -1;
        if(explained[v]>=0) return explained[v];
        vector<int> target=decisionsFor(v);
        int l=2*v+value[v];target.push_back(l);
        // Check the dictionary first: if present no precursor needs to be expanded.
        sort(target.begin(),target.end());target.erase(unique(target.begin(),target.end()),target.end());
        auto seen=dictionaryIndex.find(encodeRow(target));
        if(seen!=dictionaryIndex.end()) {++dictionaryUses;return explained[v]=seen->second;}
        vector<int> witnesses;
        for(int q:cnf[reason[v]]) if(q/2!=v && reason[q/2]>=0)
            witnesses.push_back(chartFact(q/2));
        witnesses.push_back(certificateId[reason[v]]);
        return explained[v]=introduce(move(target),witnesses);
    }
    int shareConflict(int source,const vector<int>& core) {
        vector<int> witnesses;
        for(int l:cnf[source]) if(reason[l/2]>=0) witnesses.push_back(chartFact(l/2));
        witnesses.push_back(certificateId[source]);
        return introduce(core,witnesses);
    }
    int accountRow(const vector<int>& live) {
        if(!dictionary) return -1;
        for(int j=0;j<int(rows.size());++j) {
            vector<int> unassigned;
            bool selected=false;
            for(int i:rows[j]) {
                if(value[i]==1) selected=true;
                if(value[i]<0) unassigned.push_back(i);
            }
            if(selected || unassigned!=live) continue;
            for(int i:rows[j]) if(value[i]==0) {chartFact(i);++rowImplications;}
            return j;
        }
        throw runtime_error("split lacking a source row");
    }
    int lookahead=0;
    uint64_t probes=0;
    bool auditReasons=false;
    void replayReasons(const vector<int>& core,const vector<char>& visited,int conflict) const {
        vector<int> phase(n,-1);
        for(int l:core) phase[l/2]=1-(l&1);
        for(int t:trail) if(visited[t/2] && reason[t/2]>=0) {
            int missing=-1;
            for(int l:cnf[reason[t/2]]) {
                if(phase[l/2]==(l&1)) throw runtime_error("satisfied RUP antecedent");
                if(phase[l/2]<0) {
                    if(missing>=0) throw runtime_error("nonunit RUP antecedent");
                    missing=l;
                }
            }
            if(missing!=t) throw runtime_error("unexpected RUP implied literal");
            phase[t/2]=(t&1);
        }
        for(int l:cnf[conflict]) if(phase[l/2]!=(1-(l&1)))
            throw runtime_error("RUP replay did not close");
    }
    int lastConflict=-1, originals=0;
    vector<int> reason, stamp;
    vector<char> proofUsed;
    uint64_t learned=0, learnedLiterals=0, learnedHints=0, unitProofs=0, positiveNodes=0;
    vector<int> mostRecent;
    int analyze(int conflict) {
        vector<int> stack=cnf[conflict], core;
        vector<char> visited(n);
        uint64_t hints=1;
        proofUsed[conflict]=1;
        while(!stack.empty()) {
            int l=stack.back();stack.pop_back();
            int v=l/2;
            if(visited[v]) continue;
            visited[v]=1;
            if(litValue(l)!=0) throw runtime_error("open literal in conflict graph");
            int r=reason[v];
            if(r<0) {
                core.push_back(l);
            } else {
                ++hints;proofUsed[r]=1;
                for(int q:cnf[r]) if(q/2!=v) stack.push_back(q);
            }
        }
        sort(core.begin(),core.end(),[&](int a,int b){return stamp[a/2]>stamp[b/2];});
        if(core.empty()) throw runtime_error("unconditional inconsistency contradicts known positive selectors");
        if(auditReasons) replayReasons(core,visited,conflict);
        if(dictionary) certificateId.push_back(shareConflict(conflict,core));
        int id=cnf.size();
        cnf.push_back(core);cited.push_back(0);proofUsed.push_back(0);
        if(core.size()>1) {
            watches[core[0]].push_back(id);
            watches[core[1]].push_back(id);
        } else {
            mostRecent.push_back(id);
        }
        learnedHints+=hints; learnedLiterals+=core.size(); ++learned;
        return id;
    }
    int globalUnits(size_t begin) {
        for(int r:mostRecent) {
            int l=cnf[r][0];
            if(litValue(l)==0) return analyze(r);
            if(litValue(l)<0) {setLit(l,r);++reasons;}
        }
        if(!propagate(begin)) return analyze(lastConflict);
        return -1;
    }
    pair<uint64_t,int> learnedVisit() {
        ++nodes;
        vector<vector<int>> unhit;
        for(auto& row:rows) {
            bool fixed=false;
            vector<int> possible;
            for(int i:row) {
                if(value[i]==1) fixed=true;
                if(value[i]<0) possible.push_back(i);
            }
            if(fixed) continue;
            if(possible.empty()) throw runtime_error("missed positive row");
            unhit.push_back(move(possible));
        }
        stable_sort(unhit.begin(),unhit.end(),[](const auto& a,const auto& b){return a.size()<b.size();});
        bool hasRow=!unhit.empty();
        vector<int> best=hasRow ? unhit.front() : vector<int>();
        if(lookahead && hasRow) {
            int least=n+1,bestMass=-1;
            uint64_t saveConflict=conflicts,saveReasons=reasons;
            for(int j=0;j<min<int>(lookahead,unhit.size());++j) {
                int alive=0,mass=0;
                for(int i:unhit[j]) {
                    size_t old=trail.size();setLit(2*i+1);++probes;
                    if(propagate(old)) {++alive;mass+=trail.size()-old;}
                    undo(old);
                    if(alive>least) break;
                }
                if(alive<least || (alive==least && mass>bestMass)) {best=unhit[j];least=alive;bestMass=mass;}
                if(!least) break;
            }
            conflicts=saveConflict;reasons=saveReasons;
        }
        if(!hasRow) {
            if(find(value.begin(),value.end(),-1)!=value.end()) throw runtime_error("incomplete terminal");
            if(dictionary) for(int i=0;i<n;++i) if(value[i]==1) {chartFact(i);++leafImplications;}
            if(exportProof) emitLeaf();
            ++terms;return {1,-1};
        }
        int rowNumber=accountRow(best);
        vector<int> positive(exportProof?n:0,-1),negative(exportProof?n:0,-1);
        uint64_t total=0;
        for(int i:best) {
            int val=value[i];
            if(val==0) {if(dictionary){chartFact(i);++rowImplications;}continue;}
            size_t begin=trail.size();
            if(val<0) setLit(2*i+1);
            ++choices;
            int bad=globalUnits(begin);
            if(bad<0) {
                auto sub=learnedVisit();
                total+=sub.first;
                bad=sub.second;
                if(exportProof && sub.first) positive[i]=lastTree;
            }
            if(exportProof && bad>=0) negative[i]=certificateId[bad];
            undo(begin);
            if(bad<0) {
                if(val==1) {if(dictionary){chartFact(i);++rowImplications;}break;}
                continue;
            }
            int free=-1;
            for(int q:cnf[bad]) {
                int x=litValue(q);
                if(x==1) throw runtime_error("satisfied learned subcone conflict");
                if(x<0) {
                    if(free>=0) throw runtime_error("clause failed to backjump");
                    free=q;
                }
            }
            if(free<0) {
                if(total) throw runtime_error("pruned nonempty sibling");
                return {0,bad};
            }
            if(free!=2*i || val==1) throw runtime_error("unjustified sibling deletion");
            setLit(free,bad);++reasons;++unitProofs;
            bad=globalUnits(begin);
            if(bad>=0) {
                if(total) throw runtime_error("learned contradiction after accepting sibling");
                return {0,bad};
            }
        }
        if(!total) throw runtime_error("zero row branch escaped an explicit RUP conflict");
        if(exportProof) emitSplit(rowNumber,positive,negative);
        ++positiveNodes;
        return {total,-1};
    }
    int n,threshold=0;
    vector<vector<int>> touches;
    vector<int> version;
    int epoch=0;
    uint64_t residualEntries=0, residualMass=0;
    ResidualCounter residual;
    vector<vector<int>> rows, cnf, watches;
    vector<int> value, trail;
    vector<char> cited;
    uint64_t nodes=0, conflicts=0, reasons=0, terms=0, choices=0;
    int litValue(int lit) const {
        int v=value[lit/2];
        return v<0 ? -1 : int(v==(lit&1));
    }
    void setLit(int lit, int why=-1) {
        reason[lit/2]=why;stamp[lit/2]=trail.size();
        if(dictionary) {supported[lit/2]=0;explained[lit/2]=-2;}
        assert(value[lit/2]==-1);
        value[lit/2]=lit&1;
        trail.push_back(lit);
    }
    void undo(size_t begin) {
        while(trail.size()>begin) { value[trail.back()/2]=-1;trail.pop_back(); }
    }
    bool propagate(size_t begin) {
        for(size_t at=begin;at<trail.size();++at) {
            int falseLit=trail[at]^1;
            auto& active=watches[falseLit];
            for(size_t j=0;j<active.size();) {
                int id=active[j];
                auto& cl=cnf[id];
                if(cl[0]==falseLit) swap(cl[0],cl[1]);
                if(cl[1]!=falseLit) throw runtime_error("bad watch");
                if(litValue(cl[0])==1) { ++j;continue; }
                size_t k=2;
                while(k<cl.size() && litValue(cl[k])==0) ++k;
                if(k<cl.size()) {
                    swap(cl[1],cl[k]);
                    watches[cl[1]].push_back(id);
                    active[j]=active.back();active.pop_back();
                    continue;
                }
                cited[id]=1;
                if(litValue(cl[0])==0) { lastConflict=id;++conflicts;return false; }
                ++reasons;
                setLit(cl[0],id);++j;
            }
        }
        return true;
    }
    void read() {
        int nr,nc;
        cin>>n>>nr>>nc;
        if(!cin || n<1 || nr<1) throw runtime_error("bad split data");
        value.assign(n,-1);watches.resize(n*2);cited.resize(nc);reason.resize(n);stamp.resize(n);originals=nc;proofUsed.assign(nc,0);
        rows.resize(nr);
        for(auto& r: rows) {
            int k;cin>>k;r.resize(k);
            for(int& i:r) cin>>i;
        }
        cnf.resize(nc);touches.resize(n);version.assign(nc,0);
        for(int id=0;id<nc;++id) {
            int k;cin>>k;
            auto& cl=cnf[id];cl.resize(k);
            for(int& l:cl) { int d;cin>>d;l=2*(abs(d)-1)+int(d>0); }
            for(int l:cl) touches[l/2].push_back(id);
            if(k<1) throw runtime_error("unexpected empty universal input");
            if(k==1) {
                cited[id]=1;
                if(litValue(cl[0])==0) throw runtime_error("initial contradiction");
                if(litValue(cl[0])<0) {setLit(cl[0],id);++reasons;}
            } else {
                watches[cl[0]].push_back(id);watches[cl[1]].push_back(id);
            }
        }
        if(!cin || !propagate(0)) throw runtime_error("contradictory initial clauses");
    }
    uint64_t visit() {
        ++nodes;
        if(threshold && n-trail.size()<=unsigned(threshold)) {
            ++residualEntries;++epoch;
            vector<int> map(n,-1), unassigned;
            for(int i=0;i<n;++i) if(value[i]<0) {map[i]=unassigned.size();unassigned.push_back(i);}
            ResidualCounter::Formula formula;
            for(int i:unassigned) for(int id:touches[i]) if(version[id]!=epoch) {
                version[id]=epoch;
                vector<int> rem;bool sat=false;
                for(int l:cnf[id]) {
                    int ev=litValue(l);
                    if(ev==1) {sat=true;break;}
                    if(ev<0) rem.push_back(2*map[l/2]+(l&1));
                }
                if(!sat) {
                    if(rem.size()<2) throw runtime_error("unpropagated residue");
                    formula.push_back(move(rem));
                }
            }
            residual.totalRootRows+=formula.size();
            uint64_t sum=residual.count(unassigned.size(),move(formula));
            residualMass+=sum;
            return sum;
        }
        vector<int> best;
        bool chosen=false;
        for(auto& row:rows) {
            bool fixed=false;
            vector<int> possible;
            for(int i:row) {
                if(value[i]==1) {if(fixed) throw runtime_error("multiple hits"); fixed=true;}
                else if(value[i]<0) possible.push_back(i);
            }
            if(fixed) continue;
            if(possible.empty()) throw runtime_error("missed row conflict");
            if(!chosen || possible.size()<best.size()) {best.swap(possible);chosen=true;}
        }
        if(!chosen) {
            if(find(value.begin(),value.end(),-1)!=value.end()) throw runtime_error("free option outside row partition");
            ++terms;return 1;
        }
        uint64_t count=0;
        for(int i:best) {
            ++choices;
            size_t begin=trail.size();
            setLit(2*i+1);
            if(propagate(begin)) count+=visit();
            undo(begin);
        }
        return count;
    }
};
int main(int argc,char** argv) {
    ios::sync_with_stdio(false);cin.tie(nullptr);
    Counter c;if(argc>=2)c.threshold=stoi(argv[1]);c.read();
    if(argc>=3 && stoi(argv[2])) {
        if(argc>=4)c.lookahead=stoi(argv[3]);
        if(argc>=5)c.auditReasons=stoi(argv[4]);
        if(argc>=7) c.openProof(argv[6]);
        if(argc>=6 && stoi(argv[5])) {c.dictionary=true;c.prepareDictionary();}
        if(c.exportProof && !c.dictionary) throw runtime_error("certificate export needs shared implications");
        auto total=c.learnedVisit();
        cout<<"upper "<<total.first<<" splits "<<c.nodes-c.terms<<" terminal "<<c.terms<<" choices "<<c.choices<<" conflicts "<<c.conflicts<<" learned "<<c.learned<<" learned_literals "<<c.learnedLiterals<<" RUP_hints "<<c.learnedHints<<" true_inputs_for_negative_proofs "<<count(c.proofUsed.begin(),c.proofUsed.begin()+c.originals,1)<<" all_units "<<c.reasons<<" forced_sibling_exclusions "<<c.unitProofs<<" lookahead_probes "<<c.probes<<" dictionary_derived "<<c.certRows.size()-c.baseDictionary<<" dictionary_hints "<<c.dictionaryHints<<" dictionary_literals "<<c.dictionaryLiterals<<" dictionary_uses "<<c.dictionaryUses<<" leaf_implications "<<c.leafImplications<<" row_implications "<<c.rowImplications<<" positive_internal "<<c.positiveNodes<<"\n";
        return 0;
    }
    uint64_t total=c.visit();
    cout<<"upper "<<total<<" split_nodes "<<c.nodes-c.terms-c.residualEntries<<" terminal_nodes "<<c.terms<<" chart_choices "<<c.choices
        <<" conflict_steps "<<c.conflicts<<" unit_steps "<<c.reasons<<" universal_rows_used "
        <<count(c.cited.begin(),c.cited.end(),1)<<"/"<<c.cnf.size()<<" residuals "<<c.residualEntries<<" residual_mass "<<c.residualMass<<" residual_rows "<<c.residual.totalRootRows<<" small_splits "<<c.residual.countBranches<<" component_products "<<c.residual.products<<" cache_hits "<<c.residual.hits<<" cache_keys "<<c.residual.cache.size()<<'\n';
}
