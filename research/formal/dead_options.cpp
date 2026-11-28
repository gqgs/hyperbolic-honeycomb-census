// Extract small resolution/unit-propagation refutations of a single option.
// DIMACS last clause supplies only the requested positive option numbers.
// It is NEVER added to the formula.  Output IDs are zero-based clause IDs.
#include <algorithm>
#include <cassert>
#include <chrono>
#include <fstream>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>
using namespace std;
using Clause = vector<int>;
struct Proof { vector<pair<int,int>> hints; int conflict=-1; };
struct Finder {
  int n, first;
  vector<Clause> clauses;
  vector<vector<int>> occurs;
  vector<int> units, rows;
  vector<Proof> proofs;
  vector<int> value, reason, trail;
  long long queries=0;
  int code(int k) const {return 2*(abs(k)-1)+(k>0);}
  void add(Clause c) {
    int id=clauses.size();
    for(int lit:c) occurs[code(lit)].push_back(id);
    if(c.size()<=1) units.push_back(id);
    clauses.push_back(move(c));
  }
  bool assign(int lit,int id) {
    int v=abs(lit), s=lit>0?1:-1;
    if(value[v]) return value[v]==s;
    value[v]=s;reason[v]=id;trail.push_back(lit);return true;
  }
  int propagate(const Clause& assumes) {
    ++queries;value.assign(n+1,0); reason.assign(n+1,-1);trail.clear();
    for(int lit:assumes) {bool ok=assign(lit,-1);assert(ok);}
    for(int j:units) if(clauses[j].empty()||!assign(clauses[j][0],j)) return j;
    for(size_t q=0;q<trail.size();++q) for(int j:occurs[code(-trail[q])]) {
      int free=0, forced=0;
      for(int k:clauses[j]) {
        int v=value[abs(k)];
        if(!v) {forced=k;if(++free>=2) break;}
        else if((v>0)==(k>0)) {free=2; break;}
      }
      if(free==0) return j;
      if(free==1) {bool ok=assign(forced,j); assert(ok);}
    }
    return -1;
  }
  Proof extract(int conflict) {
    vector<char> needed(n+1);
    for(int k:clauses[conflict]) needed[abs(k)]=1;
    Proof p;p.conflict=conflict;
    for(auto it=trail.rbegin();it!=trail.rend();++it) {
      int k=*it,v=abs(k),j=reason[v];
      if(!needed[v]||j<0) continue;
      p.hints.push_back({j,k});
      for(int t:clauses[j]) if(t!=k) needed[abs(t)]=1;
    }
    reverse(p.hints.begin(),p.hints.end());return p;
  }
  int learn(const Clause& assume, int conflict) {
    proofs.push_back(extract(conflict));
    Clause c;for(int k:assume)c.push_back(-k);add(c);return clauses.size()-1;
  }
  // Select a short positive row with few remaining options.  Recursive
  // cases learn negations of assumption tuples by RUP, then propagate again.
  bool refute(Clause& a,int depth,int& budget) {
    if(--budget<0)return false;
    int j=propagate(a);
    if(j>=0){learn(a,j);return true;}
    if(!depth)return false;
    vector<pair<int,Clause>> choices;
    for(int row:rows) {
      Clause rem;bool met=false;
      for(int k:clauses[row]) {if(value[k]>0) {met=true;break;} if(!value[k]) rem.push_back(k);}
      if(!met && rem.size()>1) choices.push_back({row,rem});
    }
    stable_sort(choices.begin(),choices.end(),[](auto& l,auto& r){return l.second.size()<r.second.size();});
    // Partial successes in one row may close the next without further splits.
    for(int k=0;k<min<int>(choices.size(),depth==1?30:3);++k){
      bool any=false;
      for(int v:choices[k].second) {
        if(budget<=0)return false;
        a.push_back(v);bool res=refute(a,depth-1,budget);a.pop_back();any|=res;
      }
      if(any){int end=propagate(a);if(end>=0){learn(a,end);return true;}}
    }
    return false;
  }
  bool compactRow(int v) {
    Clause a{v};
    int end=propagate(a); if(end>=0){learn(a,end);return true;}
    auto root=value;
    vector<int> status(n+1,-1), weight(n+1,0);
    Clause best; int bestCost=1000000000;
    for(int r:rows){
      bool ok=true; Clause rem;int cost=0;
      for(int k:clauses[r]){
        if(root[k]>0){ok=false;break;}
        if(root[k]<0)continue;
        if(status[k]<0){
          int dead=propagate({v,k});status[k]=(dead>=0);
          if(status[k])weight[k]=extract(dead).hints.size()+1;
        }
        if(!status[k]){ok=false;break;}
        rem.push_back(k);cost+=weight[k];if(cost>=bestCost){ok=false;break;}
      }
      if(ok && !rem.empty()){best=move(rem);bestCost=cost;}
    }
    if(best.empty())return false;
    for(int k:best){
      int d=propagate({v,k});assert(d>=0);learn({v,k},d);
    }
    end=propagate(a);assert(end>=0);learn(a,end);return true;
  }
  void solve(const string& path,const string& output,int maxdepth,int cap) {
    ifstream f(path);assert(f);string line;vector<Clause> pending;
    while(getline(f,line)) {
      if(line.empty()||line[0]=='c')continue;
      istringstream in(line);
      if(line[0]=='p') {string a,b;in>>a>>b>>n;continue;}
      int v;Clause c;while(in>>v && v)c.push_back(v);pending.push_back(move(c));
    }
    auto targets=pending.back();pending.pop_back();occurs.resize(2*n);
    for(auto& c:pending){if(all_of(c.begin(),c.end(),[](int x){return x>0;})&&c.size()>1) rows.push_back(clauses.size());add(move(c));}
    first=clauses.size();vector<int> learned(n+1,-1);int goal=targets.size(),done=0;
    if(maxdepth==-1){
      int prev;
      do { prev=done;
        for(int v:targets) if(learned[v]<0) {
          Clause a{v};int b=1;
          if(refute(a,0,b)){learned[v]=clauses.size()-1;++done;}
        }
      }while(prev<done);
      do{prev=done;
        for(int v:targets)if(learned[v]<0 && compactRow(v)){learned[v]=clauses.size()-1;++done;}
      }while(prev<done);
      cerr<<path<<" compact row "<<done<<"/"<<goal<<" nodes "<<proofs.size()<<" queries "<<queries<<"\\n";
    }
    for(int d=0;d<=maxdepth && done<goal;++d) {
      int previous;
      do{previous=done;
        for(int v:targets) if(learned[v]<0) {
          Clause a{v};int budget=cap;
          if(refute(a,d,budget)) {learned[v]=clauses.size()-1;++done;}
        }
        cerr<<path<<" depth "<<d<<" closed "<<done<<"/"<<goal<<" (candidate proof nodes "<<proofs.size()<<", queries "<<queries<<")\n";
      }while(previous<done && done<goal);
    }
    vector<bool> used(clauses.size());
    for(int v:targets)if(learned[v]>=0) used[learned[v]]=true;
    for(int j=clauses.size()-1;j>=first;--j) if(used[j]) {
      const auto& p=proofs[j-first]; used[p.conflict]=true;
      for(auto [id,k]:p.hints)used[id]=true;
    }
    ofstream out(output);assert(out);
    for(int i=0;i<first;++i)if(used[i]) out<<"i "<<i<<"\n";
    for(int i=first;i<(int)clauses.size();++i)if(used[i]){
      out<<"l "<<i;for(int k:clauses[i])out<<" "<<k;out<<" 0";
      for(auto [j,k]:proofs[i-first].hints)out<<" "<<j<<" "<<k;
      out<<" "<<proofs[i-first].conflict<<"\n";
    }
    for(int v:targets)if(learned[v]>=0) out<<"d "<<v<<" "<<learned[v]<<"\n";
  }
};
int main(int argc,char** argv){if(argc!=5)return 2;Finder f;f.solve(argv[1],argv[2],stoi(argv[3]),stoi(argv[4]));}
