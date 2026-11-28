// Cofactor the selection formula by an original seed and learn failed literals
// in the small residual. Every shortened original and derived unit retains its
// exact source ID and trail. The temporary residual CNF is independently
// reconstructed by p05_c3_cofactor.py before emitting original RUP conclusions.
#define main unused_singleton_main
#include "dead_options.cpp"
#undef main
#include <map>
#include <unordered_set>
#include <stdexcept>
#include <numeric>
struct VecHash {
  size_t operator()(const Clause& c) const {
    size_t h=131;
    for(int v:c)h=(h^(v+1025))*1099511628211ull;
    return h;
  }
};
using Pool=std::unordered_set<Clause,VecHash>;
bool subset(const Clause& a,int i,int m,Clause& s,const Pool& pool){
  if(m==0)return pool.count(s)!=0;
  for(int k=i;k+m<=(int)a.size();++k){
    s.push_back(a[k]);if(subset(a,k+1,m-1,s,pool))return true;s.pop_back();
  }
  return false;
}
int main(int argc,char** argv){
  if(argc!=8)return 2;
  Finder f;f.n=528;f.occurs.resize(1056);
  std::string line;
  std::ifstream bank(argv[2]),source(argv[1]),seeds(argv[3]),models(argv[5]);
  if(!bank||!source||!seeds||!models)return 2;
  while(std::getline(bank,line)){
    std::istringstream o(line);int b,j,v;o>>b>>j;Clause c;
    while(o>>v)c.push_back(-v-1);
    f.add(std::move(c));
  }
  int lim=0;while(std::getline(source,line)){
    if(line.empty()||line[0]=='c')continue;
    std::istringstream in(line);
    if(line[0]=='p'){std::string a,b;int n,t;in>>a>>b>>n>>t;lim=f.clauses.size()+t-1;continue;}
    if((int)f.clauses.size()==lim)break;
    Clause c;int k;while(in>>k && k)c.push_back(k);f.add(std::move(c));
  }
  if((int)f.clauses.size()!=lim)throw std::runtime_error("wrong base count");
  Clause seed;for(int k;seeds>>k;) seed.push_back(k+1);
  if(seed.empty())return 2;
  std::ofstream proto(argv[4]),out(argv[6]);
  std::vector<Clause> bans;
  while(std::getline(models,line)){
    std::istringstream in(line);Clause c;int k;while(in>>k)c.push_back(-k-1);
    bans.push_back(std::move(c));
  }
  if(f.propagate(seed)>=0)throw std::runtime_error("immediate seed conflict");
  for(int k:f.trail)proto<<"f "<<k<<" "<<f.reason[std::abs(k)]<<"\n";
  struct Restrict {int id,cost;Clause c;};
  std::vector<Restrict> work;Pool small[4],seen;
  for(int id=0;id<lim+(int)bans.size();++id){
    const Clause& original=id<lim?f.clauses[id]:bans[id-lim];Clause r;bool done=false;
    for(int k:original){
      int sign=f.value[std::abs(k)];
      if(!sign)r.push_back(k);
      else if((sign>0)==(k>0)){done=true;break;}
    }
    if(done)continue;
    std::sort(r.begin(),r.end());
    int cost=(int)original.size()-(int)r.size();
    work.push_back({id,cost,std::move(r)});
  }
  std::sort(work.begin(),work.end(),[](const auto& l,const auto& r){
    return std::tuple(l.c.size(),l.cost,l.id)<std::tuple(r.c.size(),r.cost,r.id);});
  Finder q;q.n=f.n;q.occurs.resize(q.n*2);
  for(auto& a:work){
    if(!seen.insert(a.c).second)continue;
    bool skip=false;Clause partial;
    for(int k=1;k<=3 && k<(int)a.c.size();++k){
      if(small[k].empty())continue;
      if(subset(a.c,0,k,partial,small[k])){skip=true;break;}
    }
    if(skip)continue;
    if(a.c.size()<=3)small[a.c.size()].insert(a.c);
    int i=q.clauses.size();
    proto<<"i "<<i<<" "<<a.id;for(int x:a.c)proto<<" "<<x;proto<<"\n";
    if(a.c.size()>1 && std::all_of(a.c.begin(),a.c.end(),[](int k){return k>0;}))q.rows.push_back(i);
    q.add(std::move(a.c));
  }
  q.first=q.clauses.size();int last=-1,cap=std::stoi(argv[7]);std::vector<int> set;
  for(int round=0;round<8;++round){
    int c=q.propagate({});
    if(c>=0){last=q.learn({},c);break;}
    std::vector<int> fixed=q.value;int improved=0;
    std::vector<int> order(q.n);std::iota(order.begin(),order.end(),1);
    for(int v:order){
      if(f.value[v]||fixed[v])continue;
      for(int s:{v,-v}){
        int d=q.propagate({s});
        if(d>=0){q.learn({s},d);++improved;break;}
      }
    }
    if(!improved)break;
  }
  if(last<0 && cap>0){
    Clause a;int budget=cap;
    if(q.refute(a,2,budget))last=q.clauses.size()-1;
  }
  for(int i=q.first;i<(int)q.clauses.size();++i){
    const auto& p=q.proofs[i-q.first];
    proto<<"l "<<i;for(int v:q.clauses[i])proto<<" "<<v;proto<<" 0";
    for(auto [j,k]:p.hints)proto<<" "<<j<<" "<<k;
    proto<<" "<<p.conflict<<"\n";
  }
  if(last>=0){
    proto<<"g "<<last<<"\n";out<<"p cnf "<<q.n<<" 1\n0\n";
  }else{
    int conflict=q.propagate({});
    if(conflict>=0)throw std::runtime_error("missed empty residual");
    for(int lit:q.trail)proto<<"u "<<lit<<" "<<q.reason[std::abs(lit)]<<"\n";
    std::vector<Restrict> after;
    for(int id=0;id<(int)q.clauses.size();++id){
      Clause rem;bool satisfied=false;
      for(int lit:q.clauses[id]){
        int v=q.value[std::abs(lit)];
        if(!v)rem.push_back(lit);
        else if((v>0)==(lit>0)){satisfied=true;break;}
      }
      if(!satisfied)after.push_back({id,(int)q.clauses[id].size()-(int)rem.size(),std::move(rem)});
    }
    std::sort(after.begin(),after.end(),[](const auto& l,const auto& r){
      return std::tuple(l.c.size(),l.cost,l.id)<std::tuple(r.c.size(),r.cost,r.id);});
    Pool shortRows[5],already;
    std::vector<Clause> result;
    for(auto& a:after){
      std::sort(a.c.begin(),a.c.end());
      if(!already.insert(a.c).second)continue;
      bool redundant=false;Clause partial;
      for(int n=1;n<=4 && n<(int)a.c.size();++n)
        if(!shortRows[n].empty() && subset(a.c,0,n,partial,shortRows[n])){redundant=true;break;}
      if(redundant)continue;
      if(a.c.size()<=4)shortRows[a.c.size()].insert(a.c);
      int k=result.size();proto<<"r "<<k<<" "<<a.id;
      for(int lit:a.c)proto<<" "<<lit;proto<<"\n";
      result.push_back(std::move(a.c));
    }
    out<<"p cnf "<<q.n<<" "<<result.size()<<"\n";
    for(const auto& c:result){for(int k:c)out<<k<<" ";out<<"0\n";}
    std::cerr<<"second-stage fixed "<<q.trail.size()<<" clauses "<<result.size()<<" ";
  }
  std::cerr<<"fixed "<<f.trail.size()<<" IR "<<q.first<<" local deductions "<<q.proofs.size()<<" queries "<<q.queries<<" empty "<<(last>=0)<<"\n";
}
