// Delete nonminimal seed conflicts by trie-based subset queries.
// Input rows: frequency followed by sorted zero-based chart options.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <sstream>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;
struct Core{vector<short> q;uint32_t freq;};
struct Node{vector<pair<short,int>> next;int fact=-1;};
vector<Node> tree(1);
int subset(int t,const vector<short>& xs,size_t start){
    if(tree[t].fact>=0)return tree[t].fact;
    const auto& edges=tree[t].next;
    for(size_t i=start;i<xs.size();i++){
        auto p=lower_bound(edges.begin(),edges.end(),pair<short,int>{xs[i],-1});
        if(p!=edges.end()&&p->first==xs[i]){
            int f=subset(p->second,xs,i+1);if(f>=0)return f;
        }
    }
    return -1;
}
void put(int id,const vector<short>& xs){
    int t=0;
    for(short x:xs){
        auto& edges=tree[t].next;
        auto it=lower_bound(edges.begin(),edges.end(),pair<short,int>{x,-1});
        int next;
        if(it!=edges.end()&&it->first==x)next=it->second;
        else{next=tree.size();edges.insert(it,{x,next});tree.emplace_back();}
        t=next;
    }
    tree[t].fact=id;
}
int main(int argc,char** argv){
    if(argc!=3)return 2;
    ifstream f(argv[1]);string line;vector<Core> rows;
    while(getline(f,line)){istringstream in(line);Core c{};in>>c.freq;int i;while(in>>i)c.q.push_back(i);rows.push_back(move(c));}
    sort(rows.begin(),rows.end(),[](const Core& a,const Core& b){
        if(a.q.size()!=b.q.size())return a.q.size()<b.q.size();
        if(a.freq!=b.freq)return a.freq>b.freq;
        return a.q<b.q;
    });
    vector<pair<uint64_t,int>> freq;vector<unsigned> sizes(32);
    for(size_t n=0;n<rows.size();n++){
        int j=subset(0,rows[n].q,0);
        if(j>=0){freq[j].first+=rows[n].freq;continue;}
        ++sizes[rows[n].q.size()];put(freq.size(),rows[n].q);freq.push_back({rows[n].freq,n});
    }
    sort(freq.begin(),freq.end(),greater<pair<uint64_t,int>>());
    cout<<"minimal "<<freq.size()<<" trie "<<tree.size()<<" arities";for(unsigned i=0;i<sizes.size();i++)if(sizes[i])cout<<" "<<i<<":"<<sizes[i];cout<<"\n";
    ofstream target(argv[2]);uint64_t covered=0;
    for(size_t i=0;i<freq.size();i++){auto [f,n]=freq[i];covered+=f;target<<f;for(int j:rows[n].q)target<<" "<<j;target<<"\n";
        if(i==99||i==999||i==9999||i+1==freq.size())cout<<i+1<<" covers "<<covered<<"\n";}
}
