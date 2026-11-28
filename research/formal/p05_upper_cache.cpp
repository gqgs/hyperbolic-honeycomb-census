// Extract seed supports of geometric obstructions.  This diagnostic does not
// replace the released independent numerical checkers.
#define main direct_geometry_verifier_main
#include "p05_upper_check.cpp"
#undef main
#include <algorithm>
#include <map>
#include <unordered_map>
using Key=string;
struct DepState : State {
    array<uint32_t,O> premises{};
    array<short,F> owner;
    vector<short> picked;
    DepState(){owner.fill(-1);}
};
struct SupportSearch : Verifier {
    array<int,32> path{};
    unordered_map<Key,uint32_t> negative,positive,zeros,usedPair;
    array<uint64_t,32> rejectHistogram{},treeHistogram{};
    uint64_t independent=0,branches=0;
    ofstream output;
    static unsigned size(uint32_t mask){return __builtin_popcount(mask);}
    Key key(uint32_t mask,int head=-1){
        array<int,32> v;unsigned n=0;
        for(;mask;mask&=mask-1)v[n++]=path[__builtin_ctz(mask)];
        sort(v.begin(),v.begin()+n);
        Key k;k.reserve(2*(n+1));
        for(unsigned j=0;j<n;j++){k.push_back(char(v[j]));k.push_back(char(v[j]>>8));}
        if(head>=0){k.push_back(char(head));k.push_back(char(head>>8));}
        return k;
    }
    uint32_t contradiction(const DepState& s,int k,uint32_t need,const array<Mask,O>& allowed){
        if(singles.test(k))return need;
        bool found=false;uint32_t best=0;
        for(int j:s.picked)if(allowed[k].test(j)){
            uint32_t reason=need|s.premises[j];
            if(!found || size(reason)<size(best)){best=reason;found=true;}
        }
        require(found,"no supporting conflict");return best;
    }
    bool extension(DepState& s,int i,uint32_t seed,uint32_t& bad){
        vector<pair<int,uint32_t>> todo{{i,seed}};
        for(size_t h=0;h<todo.size();h++){
            auto [k,need]=todo[h];
            if(s.forbidden.test(k)){bad=contradiction(s,k,need,pairConflict);return false;}
            if(s.selected.test(k))continue;
            s.premises[k]=need;s.selected.set(k);s.picked.push_back(k);s.forbidden|=pairConflict[k];
            if(h)++positive[key(need,k)];
            for(auto [x,y]:steps[k]){s.forward[x]=y;s.inverse[y]=x;s.owner[x]=k;}
            bitset<F> touched;
            for(auto [x,unused]:steps[k]){
                int a=x;
                for(int j=0;j<period[x]-1 && a>=0;j++,a=s.inverse[a]){
                    if(touched.test(a))continue;
                    touched.set(a);int z=a;uint32_t args=0;
                    for(int e=1;e<period[a] && z>=0;e++){
                        int opt=s.owner[z];if(opt<0){z=-1;break;}
                        args|=s.premises[opt];z=s.forward[z];
                    }
                    if(z<0)continue;
                    int must=chart[z][a];
                    if(must<0){bad=args;return false;}
                    if(s.forbidden.test(must)){bad=contradiction(s,must,args,pairConflict);return false;}
                    if(!s.selected.test(must))todo.push_back({must,args});
                }
            }
        }
        return true;
    }
    struct Sub{uint64_t mass;uint32_t support;};
    Sub analyze(const DepState& s,unsigned d){
        int r=byte();
        if(r==R)return {1,0};
        uint64_t live=0;
        for(unsigned j=0;j<rows[r].size();j+=8)live|=uint64_t(byte())<<j;
        uint64_t total=0;uint32_t joined=0,small=0;bool immediate=false;
        for(unsigned j=0;j<rows[r].size();j++){
            ++branches;int i=rows[r][j];path[d]=i;
            uint32_t self=uint32_t(1)<<d,bad=0;uint64_t mass=0;
            if(s.forbidden.test(i)){
                bad=contradiction(s,i,self,pairConflict);++usedPair[key(bad)];
                require(!(live>>j&1),"advertised pair conflict");
            }else{
                DepState t=s;
                if(extension(t,i,self,bad)){
                    require(live>>j&1,"missing consistent child");
                    auto child=analyze(t,d+1);mass=child.mass;bad=child.support;
                }else require(!(live>>j&1),"advertised geometric conflict");
            }
            total+=mass;
            if(!mass){
                require(bad!=0,"empty conflict support");++negative[key(bad)];++rejectHistogram[size(bad)];
                joined|=bad&~self;
                if(!(bad&self) && (!immediate || size(bad)<size(small))){small=bad;immediate=true;}
            }
        }
        if(total)return {total,0};
        uint32_t core=immediate?small:joined;
        ++zeros[key(core)];++treeHistogram[size(core)];if(immediate)++independent;
        return {0,core};
    }
    static int part(const Key& k,size_t p){return int(uint8_t(k[2*p]))+256*int(uint8_t(k[2*p+1]));}
    void dump(const char* label,const unordered_map<Key,uint32_t>& map){
        std::map<unsigned,uint64_t> hist;
        for(auto& [key,n]:map)++hist[key.size()/2];
        cout<<label<<" "<<map.size()<<" by arity";for(auto [k,n]:hist)cout<<" "<<k<<":"<<n;cout<<"\n";
    }
    void go(const char* t,const char* out){
        ifstream f(t,ios::binary);tree.assign(istreambuf_iterator<char>(f),istreambuf_iterator<char>());
        staticConflicts();DepState root;root.forbidden=singles;
        auto ans=analyze(root,0);require(pos==tree.size(),"unread records");
        cout<<"mass "<<ans.mass<<" branch cases "<<branches<<" zero nodes with seed-only contradiction "<<independent<<"\n";
        dump("distinct seed nogoods",negative);dump("distinct zero-node cores",zeros);
        dump("distinct chart implications (arity includes head)",positive);
        dump("distinct conflicts discharged by static pairs with composed support",usedPair);
        ofstream log(out);
        vector<pair<uint32_t,Key>> order;
        for(const auto& [k,freq]:negative)order.push_back({freq,k});
        sort(order.begin(),order.end(),greater<pair<uint32_t,Key>>());
        for(const auto& [freq,k]:order){
            log<<freq;
            for(size_t j=0;j<k.size()/2;j++)log<<" "<<part(k,j);
            log<<"\n";
        }
    }
};
int main(int argc,char** argv){if(argc!=3)return 2;SupportSearch z;z.read();z.go(argv[1],argv[2]);}
