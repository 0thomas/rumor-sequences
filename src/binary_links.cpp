// Verify the independent continuation of the binary sweep and the sharp witness.
// All inputs to this program are proposed checkpoint values, never trusted answers.
#include <cstdint>
#include <cstdio>
#include <vector>
#include <set>
#include <fstream>
#include <algorithm>
#include <stdexcept>
#include <string>
#include <omp.h>
using U=std::uint64_t;
using List=std::vector<U>;
constexpr U A=137438953472ULL, C=154685931392ULL, B=171865800576ULL;
constexpr U D=353617531486ULL, F=2071605984630ULL;
constexpr U W=17179869184ULL;
void require(bool ok) {
    if(!ok)throw std::runtime_error("invalid binary link");
}
// Half the ordinary state on an even row 2*k. Compute the next half state.
// Each input is below k. Therefore each of the two reductions needs at
// most one subtraction. No modular division in the hot loop.
inline U step(U x,U k){
    U u=x*4;
    if(u>=2*k+1)u-=2*k+1;
    if(u>=k+1)u-=k+1;
    return u;
}
static U ordinary(U start,U end,U v){
    for(U r=start+1;r<=end;++r){
        U u=v*2;
        v=u>=r?u-r:u;
    }
    return v;
}
template<int L>
void block(U* xs,const U* k0,U steps){
    for(U j=0;j<steps;++j){
        #pragma omp simd
        for(int i=0;i<L;++i)xs[i]=step(xs[i],k0[i]+j);
    }
}
static List read_cut(std::istream& f,U row,U count){
    U r;require(bool(f>>r)&&row==r);
    List a(count);
    U prev=0;
    for(U& v:a){
        require(bool(f>>v)&&v>prev&&v<r&&v%2==0);
        prev=v;
    }
    return a;
}
static void update(List& a,U s,U t,U& tracked){
    require(s<t&&s%2==0&&t%2==0&&a.size()<=32);
    auto at=std::find(a.begin(),a.end(),tracked);
    require(at!=a.end());
    alignas(64) U x[32]{},k[32]{};
    for(U i=0;i<a.size();++i){x[i]=a[i]/2;k[i]=s/2;}
    if(a.size()<=8)block<8>(x,k,(t-s)/2);
    else if(a.size()<=16)block<16>(x,k,(t-s)/2);
    else block<32>(x,k,(t-s)/2);
    tracked=2*x[at-a.begin()];
    require(tracked>0);
    std::set<U> result;
    for(U i=0;i<a.size();++i){
        require(2*x[i]<t);
        if(x[i])result.insert(2*x[i]);
    }
    a.assign(result.begin(),result.end());
    std::printf("row %llu positive %zu witness %llu\n",(unsigned long long)t,a.size(),
                (unsigned long long)tracked);std::fflush(stdout);
}
struct Link {U s,x,t,y;};
static std::vector<Link> load(){
    std::ifstream in("results/binary-links.txt");
    Link z;
    std::vector<Link> a;
    U previous=D, state=2;
    while(in>>z.s>>z.x>>z.t>>z.y){
        require(z.s==previous&&z.x==state&&z.s<z.t&&z.y>0&&z.y<z.t&&z.t<F);
        require(z.s%2==0&&z.x%2==0);
        a.push_back(z);
        previous=z.t;state=z.y;
    }
    require(in.eof()&&a.size()==101&&previous==F-1&&state==F/2&&(2*state)%F==0);
    for(U i=1;i+1<a.size();++i)require(a[i].t-a[i].s==W);
    return a;
}
static void links(const std::vector<Link>& a){
    // All full interior intervals have equal length. Boundary fragments use
    // ordinary single steps, including the final odd endpoint.
    std::vector<U> v(a.size());
    #pragma omp parallel for schedule(dynamic)
    for(int pack=-2;pack<4;++pack){
        if(pack<0){
            U i=pack==-1?0:a.size()-1;
            v[i]=ordinary(a[i].s,a[i].t,a[i].x);
            continue;
        }
        alignas(64) U x[32]{},k[32]{};
        U first=1+32*pack, count=std::min<U>(32,a.size()-1-first);
        for(U j=0;j<count;++j){x[j]=a[first+j].x/2;k[j]=a[first+j].s/2;}
        if(count<=8)block<8>(x,k,W/2);
        else block<32>(x,k,W/2);
        for(U j=0;j<count;++j)v[first+j]=x[j]*2;
    }
    for(U i=0;i<a.size();++i)require(v[i]==a[i].y);
    std::puts("101 positive links checked, final ordinary step reaches 0");std::fflush(stdout);
}
int main(int argc,char** argv){
    if(argc!=2)return 2;
    std::string mode=argv[1];
    if(mode!="test"&&mode!="tail"&&mode!="bridge")return 2;
    omp_set_num_threads(std::min(4,omp_get_max_threads()));
    for(U k=1;k<=2048;++k)for(U x=0;x<k;++x)
        require(2*step(x,k)==(2*((4*x)%(2*k+1)))%(2*k+2));
    std::ifstream f("results/binary-cuts.txt");
    auto a=read_cut(f,C,31),a2=read_cut(f,B,15);
    std::string extra;require(!(f>>extra));
    auto chain=load();
    if(mode=="test"){std::puts("binary link tests passed");return 0;}
    if(mode=="tail"){links(chain);return 0;}
    U y=ordinary(A,C,19);
    require(y==7119227658ULL);
    std::printf("witness from %llu seed 19 through %llu at %llu\n",
       (unsigned long long)A,(unsigned long long)C,(unsigned long long)y);std::fflush(stdout);
    update(a,C,B,y);
    require(a==a2&&y==124704529888ULL);
    for(U s=B;s<D;){
        U t=std::min(s+W,D);
        update(a,s,t,y);s=t;
    }
    require(a==List{2}&&y==2);
}
