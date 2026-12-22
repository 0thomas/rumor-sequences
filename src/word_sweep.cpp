// Alternative binary sweep. Enumerate words by updating the sum at each
// carry. Use even half-states and one private bitmap per worker. Compile
// without NDEBUG, since the small self-checks use assert.
#include <algorithm>
#include <bit>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <omp.h>
#include <stdexcept>
#include <string>
#include <vector>
using u64=std::uint64_t;
using u32=std::uint32_t;
struct Support {
    int h;
    u64 t,groups,words=0;
    std::vector<int> rank;
    std::vector<u32> residue;
    Support():h(0),t(0),groups(0){}
    Support(u64 row,int depth):h(depth),t(row),groups((row+(1ull<<depth)-1)>>depth){
        assert(t%2==0&&h>=2&&h<=28);
        u32 P=1u<<h;
        std::vector<bool> live(P/2);
        // For U with final quotient least significant, f(U)=sum_j (j-T) 2^j U_j.
        u32 f=0;
        for(u32 u=0;u<P;++u){
            assert((f&1)==0);
            live[(f&(P-1))>>1]=true;
            f+=(2u<<std::countr_one(u))-2-u32(t);
        }
        if(h<=21)rank.resize(P/2,-1);
        for(u32 i=0;i<P/2;++i)if(live[i]){
            if(!rank.empty())rank[i]=int(residue.size());
            residue.push_back(i);
        }
        words=(residue.size()+63)/64;
    }
    u64 bytes()const{return groups*words*8;}
    u64 id(u64 x)const{
        int k=rank[x&((1u<<(h-1))-1)];
        if(k<0){std::fprintf(stderr,"unreachable residue at %lu half %lu\n",t,x);std::abort();}
        return (x>>(h-1))*(64*words)+u32(k);
    }
};
using Vec=std::vector<u64>;
struct States{
    bool full=false,flat=false;
    u64 t=0,n=0;
    Support support;
    Vec a;
    template<class F> void each(u64 lo,u64 hi,F f)const{
        if(flat){for(u64 q=lo;q<hi;++q)f(a[q]);return;}
        const auto& R=support.residue;
        for(u64 g=lo;g<hi;++g){
            const u64 x=g<<(support.h-1);
            if(full){
                for(auto r:R)if(x+r&&(x+r)<t/2)f(x+r);
            }else{
                u64 q=g*support.words;
                for(u64 j=0;j<support.words;++j)
                    for(u64 w=a[q+j];w;w&=w-1)f(x+R[64*j+std::countr_zero(w)]);
            }
        }
    }
    u64 length()const{return flat?a.size():support.groups;}
    void print()const{
        std::cout << t << ' ' << n;
        if(n<=32)each(0,length(),[](u64 x){std::cout << ' ' << x*2;});
        std::cout << std::endl;
    }
};
inline u64 step(u64 x,u64 k){
    u64 v=x*4;
    v=std::min(v,v-(2*k+1));
    return std::min(v,v-k-1);
}
template<int N> inline void forward(u64 *x,u64 k,u64 end){
    for(;k<end;++k){
        for(int i=0;i<N;++i)x[i]=step(x[i],k);
    }
}
int threads=4;
States image(const States& in,u64 jump,bool packed=false){
    States out;
    out.t=in.t+jump;
    out.flat=!packed && in.n<=30000000;
    int use=int(std::min(u64(threads),std::max(u64(1),in.n/32)));
    if(!out.flat){
        // A 2^h-step congruence modulus needs only h prior updates.
        int h=int(std::min(u64(19),jump));
        out.support=Support(out.t,h);
        auto available=(12ull<<30)-in.a.size()*8;
        if(out.support.bytes()>available)throw std::runtime_error("bitmap would exceed memory");
        use=std::min(use,int(available/out.support.bytes()));
    }
    std::vector<Vec> maps(use);
    u64 seen=0;
    #pragma omp parallel num_threads(use) reduction(+:seen)
    {
        const int tid=omp_get_thread_num();
        const int team=omp_get_num_threads();
        if(team!=use)std::abort();
        Vec& a=maps[tid];
        if(!out.flat)a.resize(out.support.bytes()/8);
        else a.reserve(in.n/team+2048);
        alignas(64) u64 buf[64]={};
        int pos=0;
        const u64 end=out.t/2;
        auto flush=[&](){
            u64 e;
            for(u64 j=in.t/2;j<end;j=e){
                e=std::min(end,j+(1ul<<24));
                if(pos<=1)forward<1>(buf,j,e);
                else if(pos<=8)forward<8>(buf,j,e);
                else if(pos<=16)forward<16>(buf,j,e);
                else if(pos<=32)forward<32>(buf,j,e);
                else forward<64>(buf,j,e);
            }
            if(out.flat){for(int i=0;i<pos;++i)if(buf[i])a.push_back(buf[i]);}
            else for(int i=0;i<pos;++i){
                u64 x=buf[i];
                if(!x)continue;
                u64 k=out.support.id(x);
                a[k/64]|=1ull<<(k%64);
            }
            pos=0;
        };
        in.each(in.length()*tid/team,in.length()*(tid+1)/team,[&](u64 x){
            buf[pos++]=x;
            ++seen;
            if(pos==64){
                flush();
            }
        });
        if(pos)flush();
    }
    if(seen!=in.n)throw std::runtime_error("wrong input size");
    out.a=std::move(maps[0]);
    if(out.flat){
        out.a.reserve(seen);
        for(int i=1;i<use;++i)out.a.insert(out.a.end(),maps[i].begin(),maps[i].end());
        std::sort(out.a.begin(),out.a.end());
        out.a.erase(std::unique(out.a.begin(),out.a.end()),out.a.end());
        out.n=out.a.size();
    }else{
        u64 cnt=0;
        #pragma omp parallel for reduction(+:cnt) num_threads(use)
        for(u64 j=0;j<out.a.size();++j){
            u64 a=out.a[j];
            for(int i=1;i<use;++i)a|=maps[i][j];
            out.a[j]=a;cnt+=std::popcount(a);
        }
        out.n=cnt;
    }
    return out;
}
void selftest(){
    for(u64 k=2;k<512;++k)for(u64 y=0;y<k;++y)
        assert(step(y,k)==(4*y%(2*k+1))%(k+1));
    for(int h=2;h<=16;++h)for(u64 T:{u64(20002),u64(1)<<37,(u64(1)<<37)+60}){
        Support a(T,h);
        std::vector<bool> used(1u<<(h-1));
        for(u32 U=0;U<(1u<<h);++U){
            u64 z=0;
            for(int j=0;j<h;++j)if((U>>j)&1)z+=(u64(j)-T)<<j;
            auto id=(z% (1u<<h))/2;
            assert(a.rank[id]>=0 && a.residue[a.rank[id]]==id);
            used[id]=true;
        }
        assert(std::count(used.begin(),used.end(),true)==int(a.residue.size()));
        for(u64 x=0;x<160;++x){
            u64 y=x;
            for(u64 j=T-h+1;j<=T;++j)y=y*2%j;
            assert(y%2==0);a.id(y/2);
        }
    }
    // Test both storage modes on an actual image against single-step arithmetic.
    for (u64 T : {2000,12946,50192}) {
        States a;
        a.t=T; a.full=true; a.support=Support(T,10);
        Vec oracle;
        a.each(0,a.length(),[&](u64 x){oracle.push_back(x*2);});
        a.n=oracle.size();
        for (u64 d : {32,64,128}) {
            for (auto& x:oracle)
                for (u64 m=a.t+1; m<=a.t+d; ++m) x=2*x%m;
            std::sort(oracle.begin(),oracle.end());
            oracle.erase(std::unique(oracle.begin(),oracle.end()),oracle.end());
            if (!oracle.empty() && oracle[0]==0) oracle.erase(oracle.begin());
            a=image(a,d,d==32);
            Vec actual;
            a.each(0,a.length(),[&](u64 x){actual.push_back(x*2);});
            if (actual!=oracle) throw std::runtime_error("small sweep disagrees");
        }
    }
}
int main(int argc,char**argv){
    if(argc!=2)return 2;
    std::string mode(argv[1]);
    if(mode!="test" && mode!="full")return 2;
    omp_set_dynamic(0);
    threads=std::min(4,omp_get_max_threads());
    selftest();
    if(mode=="test"){
        std::puts("word tests passed");
        return 0;
    }
    const u64 T=137506062336ULL;
    const int h=26;
    States a;
    a.t=T;a.full=true;a.support=Support(T,h);
    const auto& R=a.support.residue;
    a.n=(T>>h)*R.size()-1;
    if(T%(1ull<<h)||R.size()!=5046784||a.n!=10340860415ULL)return 3;
    a.print();
    for(u64 d=128;a.t<154685931392ULL;d*=2){
        a=image(a,d);
        a.print();
    }
    return a.t==154685931392ULL&&a.n==31?0:4;
}
