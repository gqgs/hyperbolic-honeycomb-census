// Extract conditional geometric RUP clauses for original chart 3.
// The last clause of the dead-option DIMACS is deliberately discarded.
// The side input uses ZERO-based chart numbers; trace literals are DIMACS.
#define main old_singleton_main
#include "dead_options.cpp"
#undef main
#include <stdexcept>

int main(int argc,char** argv) {
  if (argc!=6 && argc!=7) return 2;
  Finder f;
  std::ifstream input(argv[1]), goals(argv[2]);
  if (!input || !goals) throw std::runtime_error("unreadable input");
  std::string line;
  int total=0;
  while (std::getline(input,line)) {
    if(line.empty() || line[0]=='c') continue;
    std::istringstream in(line);
    if(line[0]=='p') {
      std::string p,cnf;
      in>>p>>cnf>>f.n>>total;
      if(cnf!="cnf" || f.n!=528) throw std::runtime_error("unexpected problem");
      f.occurs.resize(2*f.n);
      if(argc==7){
        std::ifstream bank(argv[6]); std::string data;
        if(!bank) throw std::runtime_error("unreadable bank");
        while(std::getline(bank,data)){
          std::istringstream row(data);int b,j,i; row>>b>>j;
          Clause cl;
          while(row>>i) cl.push_back(-1-i);
          f.add(std::move(cl));
        }
        total+=f.clauses.size();
      }
      continue;
    }
    if((int)f.clauses.size()==total-1) break;
    int k; Clause c;
    while(in>>k && k) c.push_back(k);
    if(c.size()>=2 && std::all_of(c.begin(),c.end(),[](int x){return x>0;}))
      f.rows.push_back(f.clauses.size());
    f.add(std::move(c));
  }
  f.first=f.clauses.size();
  if(f.first!=total-1) throw std::runtime_error("incomplete geometry");
  std::vector<std::pair<Clause,int>> roots;
  while(std::getline(goals,line)) {
    Clause a; int k;
    std::istringstream in(line);
    while(in>>k) a.push_back(k+1);
    if(!a.empty()) roots.push_back({std::move(a),-1});
  }
  int depth=std::stoi(argv[4]),limit=std::stoi(argv[5]);
  for(int d=0; d<=depth; ++d) {
    auto t=std::chrono::steady_clock::now();
    for(auto& [a,j]:roots) if(j<0) {
      int budget=limit;
      if(f.refute(a,d,budget)) j=(int)f.clauses.size()-1;
    }
    int done=std::count_if(roots.begin(),roots.end(),[](const auto& it){return it.second>=0;});
    std::cerr<<"depth "<<d<<" solved "<<done<<"/"<<roots.size()<<" queries "<<f.queries<<" seconds "
      <<std::chrono::duration<double>(std::chrono::steady_clock::now()-t).count()<<"\n";
    std::vector<bool> used(f.clauses.size());
    for(const auto& [a,j]:roots) if(j>=0) used[j]=true;
    for(int j=(int)used.size()-1;j>=f.first;--j) if(used[j]){
      const auto& p=f.proofs[j-f.first];used[p.conflict]=true;
      for(auto [id,k]:p.hints) used[id]=true;
    }
    std::ofstream out(argv[3]);
    if(!out) throw std::runtime_error("unwritable trace");
    for(int j=0;j<f.first;++j) if(used[j]) out<<"i "<<j<<"\n";
    for(int j=f.first;j<(int)used.size();++j) if(used[j]) {
      out<<"l "<<j;
      for(int l:f.clauses[j])out<<" "<<l;
      out<<" 0";
      const auto& p=f.proofs[j-f.first];
      for(auto [id,l]:p.hints)out<<" "<<id<<" "<<l;
      out<<" "<<p.conflict<<"\n";
    }
    for(auto& [a,j]:roots) if(j>=0) {
      out<<"g "<<j;
      for(int l:a) out<<" "<<l-1;
      out<<"\n";
    }
    if(done==(int)roots.size())break;
  }
}
