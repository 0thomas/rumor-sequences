// Alternate check with ordinary, single-row updates everywhere. Check joins
// by replaying whole intervals, with the witness in lane zero of each cut.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
using U = std::uint64_t;
using Vec = std::vector<U>;
static void check(bool passed) {
    if (!passed) throw std::runtime_error("single-step replay failed");
}
static constexpr U A=137438953472ULL, P=154685931392ULL, Q=171865800576ULL;
static constexpr U D=353617531486ULL, F=2071605984630ULL;
template<int N> static inline void advance(U* xs, const U* start, U length) {
    for (U j=1; j<=length; ++j) {
        #pragma omp simd
        for (int i=0; i<N; ++i) {
            U m=start[i]+j, y=xs[i]*2;
            xs[i]=y>=m?y-m:y;
        }
    }
}
static Vec read(std::istream& f, U row, int n) {
    U m;
    check(bool(f>>m) && m==row);
    Vec a(n);
    U prev=0;
    for (auto& x:a) { check(bool(f>>x)&&prev<x&&x<m); prev=x; }
    return a;
}
static Vec image(Vec a, U s, U t, U& x) {
    auto it=std::find(a.begin(),a.end(),x);
    check(it!=a.end() && a.size()<=32);
    std::iter_swap(a.begin(),it);
    alignas(64) U v[32]{}, rows[32]{};
    std::copy(a.begin(),a.end(),v);
    std::fill(rows,rows+32,s);
    if (a.size()==1) advance<1>(v,rows,t-s);
    else if (a.size()<=16) advance<16>(v,rows,t-s);
    else advance<32>(v,rows,t-s);
    x=v[0];
    check(0<x && x<t);
    a.assign(v,v+a.size());
    std::sort(a.begin(),a.end());
    a.erase(std::unique(a.begin(),a.end()),a.end());
    if (!a[0]) a.erase(a.begin());
    return a;
}
static void bridge() {
    std::ifstream f("results/binary-cuts.txt");
    auto p=read(f,P,31),q=read(f,Q,15);
    std::string extra;
    check(!(f>>extra));
    U x=19;
    auto first=image({x},A,P,x);
    check(x==7119227658ULL && first==Vec{x});
    check(image(p,P,Q,x)==q && x==124704529888ULL);
    check(image(q,Q,D,x)==Vec{2} && x==2);
    std::cout<<"single steps from witness and both finite sets checked\n";
}
struct Link {U r,x,t,y;};
static void tail() {
    std::ifstream f("results/binary-links.txt");
    std::array<Link,101> a;
    U end=D, last=2;
    for (auto& z:a) {
        check(bool(f>>z.r>>z.x>>z.t>>z.y) && z.r==end && z.x==last);
        check(z.r<z.t && z.t<F && z.y && z.y<z.t);
        end=z.t; last=z.y;
    }
    std::string extra;
    check(!(f>>extra) && end==F-1 && last*2==F);
    for (unsigned i=0; i<a.size();) {
        alignas(64) U xs[32]{}, rows[32]{};
        U len=a[i].t-a[i].r;
        unsigned n=0;
        while (n<32 && i+n<a.size() && a[i+n].t-a[i+n].r==len) {
            xs[n]=a[i+n].x; rows[n]=a[i+n].r; ++n;
        }
        if (n==1) advance<1>(xs,rows,len);
        else advance<32>(xs,rows,len);
        for (unsigned j=0; j<n; ++j) check(xs[j]==a[i+j].y);
        i+=n;
    }
    check(2*last%F==0);
    std::cout<<"all 101 intervals and the final zero checked in single steps\n";
}
int main(int argc, char **argv) {
    if (argc!=2) return 2;
    std::string mode(argv[1]);
    if (mode=="bridge") bridge();
    else if (mode=="tail") tail();
    else if (mode=="test") {
        U x=5;
        check(image({1,3,5},8,9,x)==Vec({1,2,6}) && x==1);
        for (U m=1;m<=300;++m) for (U z=0; z<=m; ++z) {
            U v=z, direct=z;
            for (U i=1;i<=200;++i) direct=2*direct%(m+i);
            advance<1>(&v,&m,200);
            check(v==direct);
        }
        std::cout<<"single-step tests passed\n";
    } else return 2;
}
