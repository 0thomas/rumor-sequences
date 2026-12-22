// Union over first multiples of the base. Prints b, S, last zero row, witness at S.
// With argument mirror, use the distance to the top of the row instead of the residue.
// All work is deterministic. A range check failure terminates the entire run.
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <algorithm>
#include <stdexcept>
#include <vector>
#include <string>
#include <omp.h>
using U = std::uint64_t;
struct Result { U b, s, last, seed; };
struct Node { U state, label; };
constexpr U maxrow = (U(1)<<43);
template<bool mirror>
Result solve(U b,U limit) {
    U s=(limit/b+1)*b;
    std::vector<Node> v;
    for(U x=b;x<s;x+=b)v.push_back({mirror?s-x:x,x});
    Result ans{b,s,0,0};
    U t=s;
    while(!v.empty()){
        if(t>=maxrow)std::abort();
        // Sort and merge once per block. The two reductions use different block lengths.
        U end=std::min(maxrow,t+std::min<U>(1<<24,1+t/(v.size()*(mirror?2:5))));
        for(auto& p:v){
            U m=t, a=p.state;
            while(a && m<end){
                ++m;
                if constexpr(mirror)a=b*(a+1)%m;
                else a=b*a%m;
            }
            p.state=a;
            if(!a && (m>ans.last || (m==ans.last && p.label<ans.seed))){
                ans.last=m;
                ans.seed=p.label;
            }
        }
        t=end;
        std::sort(v.begin(),v.end(),[](Node p,Node q){
            return p.state!=q.state ? p.state<q.state : p.label<q.label;
        });
        v.erase(std::unique(v.begin(),v.end(),[](Node p,Node q){return p.state==q.state;}),v.end());
        if(!v.empty() && v.front().state==0)v.erase(v.begin());
    }
    if(!ans.seed||ans.last<=s)std::abort();
    return ans;
}
int main(int argc,char**argv){
    if(argc!=5){std::cerr<<"usage: base_sweep direct|mirror N lo hi\n";return 2;}
    const bool mirror=std::string(argv[1])=="mirror";
    if(!mirror&&std::string(argv[1])!="direct")return 2;
    U limit=std::stoull(argv[2]),lo=std::stoull(argv[3]),hi=std::stoull(argv[4]);
    if(limit>=(U(1)<<20)||lo<2||hi<lo||hi>limit)return 2;
    std::setvbuf(stdout,nullptr,_IOLBF,0);
    omp_set_num_threads(std::min(4,omp_get_max_threads()));
    #pragma omp parallel for schedule(dynamic,4)
    for(U i=0;i<hi-lo+1;++i){
        U b=mirror?hi-i:lo+i;
        auto r=mirror?solve<true>(b,limit):solve<false>(b,limit);
        std::printf("%llu %llu %llu %llu\n",(unsigned long long)b,(unsigned long long)r.s,
            (unsigned long long)r.last,(unsigned long long)r.seed);
    }
}
