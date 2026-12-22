// Second implementation of the binary upper bound.
// Unsigned 64-bit arithmetic. Subtractions inside reduce_pair intentionally wrap.
// Control parameters are fixed so that all row, count and index bounds are explicit.
#include <algorithm>
#include <atomic>
#include <bit>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <limits>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>
#include <omp.h>
using U = std::uint64_t;
using I = std::uint32_t;
using List = std::vector<U>;
static void require(bool ok) {
    if (!ok) throw std::runtime_error("binary sweep invariant failed");
}

// Residues of full states, including zero. Grow a set by one cyclic translate
// at a time, consuming only the old prefix. No word counter or carry formula.
struct Codes {
    int h;
    I period;
    std::vector<I> values;
    std::vector<I> idx;
    Codes(U row, int depth, bool lookup) : h(depth), period(1u<<h), values{0} {
        std::vector<bool> used(period);
        used[0] = true;
        for (int j=h-1; j>=0; --j) {
            I delta = (I(j)-I(row))<<j;
            auto n = values.size();
            for (std::size_t k=0; k<n; ++k) {
                I t = (values[k]+delta) & (period-1);
                if (!used[t]) { used[t]=true; values.push_back(t); }
            }
        }
        std::sort(values.begin(),values.end());
        if (lookup) {
            idx.assign(period,UINT32_MAX);
            for (I j=0; j<values.size(); ++j) idx[values[j]]=j;
        }
    }
};

// The cut set is either an implicit periodic set, a shared bitmap, or a sorted list.
// Each bitmap bit denotes a single full state. The last partial period is bounded by row.
struct Cut {
    U row, count=0;
    Codes code;
    List bits, list;
    enum Mode {Start, Packed, Plain} mode;
    Cut(U r, int h, Mode mode):row(r),code(r,h,mode==Packed),mode(mode) {
        if (mode==Packed) bits.resize((slots()+63)/64);
        if (mode==Start) count=slots()-1;
    }
    U slots() const {
        return (row>>code.h)*code.values.size()+
            (std::lower_bound(code.values.begin(),code.values.end(),row&(code.period-1))-code.values.begin());
    }
    void mark(U v) {
        if (v>=row) std::abort();
        if (!v) return;
        I a = code.idx[v&(code.period-1)];
        if (a==UINT32_MAX) std::abort();
        U id=(v>>code.h)*code.values.size()+a;
        std::atomic_ref<U>(bits[id>>6]).fetch_or(U(1)<<(id&63),std::memory_order_relaxed);
    }
    U decode(U id) const {
        U n=code.values.size();
        return ((id/n)<<code.h)+code.values[id%n];
    }
    void report() const {
        std::printf("%llu %llu",(unsigned long long)row,(unsigned long long)count);
        if (mode==Plain && count<=32)
            for (U v:list) std::printf(" %llu",(unsigned long long)v);
        std::puts(""); std::fflush(stdout);
    }
};
static inline U reduce_pair(U v,U r) {
    // At rows r+1 and r+2 the possible total subtractions are
    // 0, r+2, 2r+2, 3r+4. Choose the greatest affordable one.
    U a=v*4;
    return std::min(std::min(a,a-(r+2)),std::min(a-(2*r+2),a-(3*r+4)));
}
template<int L> static inline void advance(U* x,U first,U end) {
    for (U r=first; r<end; r+=2) {
        #pragma omp simd
        for (int k=0; k<L; ++k) x[k]=reduce_pair(x[k],r);
    }
}
static Cut propagate(const Cut& c,U end,bool force=false) {
    require(c.row<end && !(end%2) && end<=(1ULL<<40));
    bool dense=force||c.count>40000000;
    Cut q(end,dense ? int(std::min<U>(18,end-c.row)) : 1,dense?Cut::Packed:Cut::Plain);
    int nt=omp_get_max_threads();
    std::vector<List> buckets(nt);
    U total=0;
    U units = c.mode==Cut::Start ? ((c.row+ c.code.period-1)>>c.code.h) :
        (c.mode==Cut::Packed ? c.bits.size() : c.list.size());
    U slots=c.slots();
    #pragma omp parallel reduction(+:total)
    {
        int tid=omp_get_thread_num();
        List& output=buckets[tid];
        alignas(64) U buf[32]{};
        int pending=0;
        auto move=[&](){
            if(!pending)return;
            if(pending<=8)advance<8>(buf,c.row,end);
            else if(pending<=16)advance<16>(buf,c.row,end);
            else advance<32>(buf,c.row,end);
            for (int k=0; k<pending; ++k) {
                if(dense)q.mark(buf[k]);
                else if(buf[k])output.push_back(buf[k]);
            }
            total+=pending;
            pending=0;
        };
        auto put=[&](U x){
            if(!x||x>=c.row) std::abort();
            buf[pending++]=x;
            if(pending==32)move();
        };
        if (c.mode==Cut::Start) {
            #pragma omp for schedule(static)
            for (U g=0; g<units; ++g)
                for(I v:c.code.values){
                    U x=(g<<c.code.h)+v;
                    if(x && x<c.row)put(x);
                }
        } else if(c.mode==Cut::Packed) {
            #pragma omp for schedule(static)
            for(U j=0; j<units; ++j) {
                U mask=c.bits[j];
                while(mask) {
                    U k=64*j+std::countr_zero(mask);
                    if(k>=slots) std::abort();
                    put(c.decode(k));
                    mask&=mask-1;
                }
            }
        } else {
            // Keep at least one SIMD vector of work together in the last stages.
            #pragma omp for schedule(static,16)
            for(U j=0; j<units; ++j)put(c.list[j]);
        }
        move();
    }
    require(total==c.count);
    if(dense) {
        for(U mask:q.bits)q.count+=std::popcount(mask);
    } else {
        for(const auto& block:buckets)q.list.insert(q.list.end(),block.begin(),block.end());
        std::sort(q.list.begin(),q.list.end());
        q.list.erase(std::unique(q.list.begin(),q.list.end()),q.list.end());
        q.count=q.list.size();
    }
    return q;
}
static void test(){
    for(U r=2;r<4096;r+=2)for(U v=0;v<r;++v)
        require(reduce_pair(v,r)==(2*((2*v)%(r+1)))%(r+2));
    for(U r:{1000,2134,10000,16384,60066}){
        int h=9;
        Cut c(r,h,Cut::Start);
        List model;
        for(U y=1;y<r;++y){
            bool ok=false;
            for(U w=0; w<(1U<<h)&&!ok; ++w) {
                U z=y;
                for(int j=0;j<h;++j)if((w>>j)&1)z+=(r-j)<<j;
                ok=z%(1U<<h)==0;
            }
            if(ok)model.push_back(y);
        }
        require(c.count==model.size());
        for(U d:{8,16,24,44}){
            U end=c.row+d;
            for(auto& x:model)for(U m=c.row+1;m<=end;++m)x=2*x%m;
            std::sort(model.begin(),model.end());
            model.erase(std::unique(model.begin(),model.end()),model.end());
            if(!model.empty()&&!model.front())model.erase(model.begin());
            c=propagate(c,end,d<24);
            List actual=c.list;
            if(c.mode==Cut::Packed)for(U j=0;j<c.slots();++j)
                if(c.bits[j>>6]>>(j&63)&1)actual.push_back(c.decode(j));
            require(actual==model);
        }
    }
}
int main(int argc,char** argv){
    if(argc!=2||(std::string(argv[1])!="test"&&std::string(argv[1])!="full"))return 2;
    omp_set_dynamic(0);
    omp_set_num_threads(std::min(4,omp_get_max_threads()));
    test();
    if(std::string(argv[1])=="test"){std::puts("binary tests passed");return 0;}
    Cut c(137506062336ULL,26,Cut::Start);
    require(c.code.values.size()==5046784&&c.count==10340860415ULL);
    c.report();
    for(U d=128;c.row<154685931392ULL;d*=2) {
        c=propagate(c,c.row+d);
        c.report();
    }
    require(c.row==154685931392ULL&&c.count==31);
}
