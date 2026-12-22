// Compute the entire step function of the worst first zero, from upper bounds.
// Input: sorted or unsorted table of the first three base_sweep columns, covering 2,...,M.
// Output: lo hi C b seed (a direct witness at lo). Intervals in decreasing order.
// Cache only bounds that hold on the entire current prefix. Recompute the
// largest challenger when a coarse bound fails to be attained.
#include <cstdint>
#include <cstdio>
#include <algorithm>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <vector>
#include <tuple>
#include <limits>
using U=std::uint64_t;
struct Bound {U b,cut,last,seed; bool exact=false;};
struct Item {U v,label;};
constexpr U cap=U(1)<<43;
static void check(bool ok){if(!ok)throw std::runtime_error("invalid bound or range");}
static U mult(U n,U b){return b*(n/b+1);}
struct Active {
    std::vector<Item> a;
    U b,t,last=0,who=0;
    Active(U p,U start,bool exact):b(p),t(start){
        if(exact){for(U x=1;x<=start;++x)a.push_back({x,x});}
        else {for(U x=p;x<start;x+=p)a.push_back({x,x});}
    }
    void step(U end){
        check(t<end&&end<=cap);
        for(Item& i:a) {
            U row=t;
            while(i.v&&row<end)i.v=b*i.v%(++row);
            if(!i.v&&(row>last||(row==last&&i.label<who)))last=row,who=i.label;
        }
        t=end;
        std::sort(a.begin(),a.end(),[](Item i,Item j){return std::tie(i.v,i.label)<std::tie(j.v,j.label);});
        a.erase(std::unique(a.begin(),a.end(),[](Item i,Item j){return i.v==j.v;}),a.end());
        if(!a.empty()&&!a.front().v)a.erase(a.begin());
    }
    // Stop at the requested row or as soon as at most keep states survive.
    void go(U end,U keep=0){
        while(a.size()>keep && t<end){
            U jump=std::min<U>(1<<25,2+t/(a.size()*3));
            step(std::min(end,t+jump));
        }
    }
};
static Bound tighter(U p,U n,bool exact){
    U r=exact?n:mult(n,p);
    Active v(p,r,exact);
    v.go(cap);
    check(v.a.empty()&&v.last>r);
    return {p,r,v.last,v.who,exact};
}
// Stop well short of a potentially very long last orbit. All states still
// alive at this checkpoint attain d.last, by uniqueness or by integrality.
static U checkpoint(const Bound& d){
    Active v(d.b,d.cut,d.exact);
    v.go(d.last-1,1);
    check(!v.a.empty());
    return v.t;
}
static U witness(U b,U start,U target,bool exact){
    Active c(b,start,exact);
    c.go(target);
    if(c.a.empty())return 0;
    return c.a.front().label;
}
static std::pair<U,U> onset(Bound d,U high){
    const U b=d.b;
    U stop=checkpoint(d),a=b;
    if(!d.exact){
        // Can a multiple at j*b still contribute? This predicate increases in j.
        U lo=1,hi=d.cut/b;
        while(hi>lo+1){
            U j=(lo+hi)/2;
            if(witness(b,b*j,stop,false))hi=j;
            else lo=j;
        }
        a=lo*b; // earlier launches cannot reach the record
        if(a>high)return {0,0};
        high=std::min(high,hi*b-1);
        // To find a witness avoid a full sweep for the usual prime-base case.
        // Pull a surviving multiple back across one block, checking each equation.
        U y=witness(b,hi*b,stop,false);
        check(y&&!(y%b));
        std::vector<U> inv(b,0);
        bool bijective=true;
        for(U j=1;j<b;++j) {
            std::int64_t r=a+j, s=b, x=0, z=1;
            while(s){
                auto q=r/s; r-=q*s; x-=q*z; std::swap(r,s); std::swap(x,z);
            }
            if(r!=1){bijective=false;break;}
            if(x<0)x+=a+j;
            inv[j]=x;
            check((inv[j]*b)%(a+j)==1);
        }
        if(bijective){
            for(U w=y/b;w<hi*b;w+=hi){
                U x=w,j=b-1;
                while(j && x<a+j){x=x*inv[j]%(a+j);--j;}
                if(!j&&x>0&&x<=a){
                    U z=x;
                    for(U m=a+1;m<=hi*b;++m)z=b*z%m;
                    check(z==y);
                    return {a,x};
                }
            }
        }
    }
    // Exact fallback. At n the positive seeds 1 through n realize every
    // possible positive future from launches at or before n.
    U x=witness(b,a,stop,true);
    if(x)return {a,x};
    if(a==high)return {0,0};
    x=witness(b,high,stop,true);
    if(!x)return {0,0};
    while(high>a+1){
        U n=(a+high)/2, z=witness(b,n,stop,true);
        if(z)high=n,x=z; else a=n;
    }
    return {high,x};
}
int main(int argc,char** argv){
    if(argc!=2)return 2;
    U M=std::stoull(argv[1]);
    check(2<=M&&M<(U(1)<<20));
    std::vector<Bound> tab(M+1);
    U b,s,t,count=0;
    while(std::cin>>b>>s>>t){
        check(2<=b&&b<=M&&!tab[b].b&&s==mult(M,b)&&s<t&&t<=cap);
        tab[b]={b,s,t,0};
        ++count;
    }
    check(count==M-1);
    U H=M;
    while(H>=2){
        auto it=std::max_element(tab.begin()+2,tab.begin()+H+1,
            [](const Bound& x,const Bound& y){return x.last<y.last;});
        Bound d=*it;
        check(d.b<=H);
        auto [n,w]=onset(d,H);
        if(n){
            std::cout<<n<<' '<<H<<' '<<d.last<<' '<<d.b<<' '<<w<<std::endl;
            H=n-1;
        }else{
            // The inherited bound was not attained. Try the closer multiple once,
            // then use all seeds at H if that upper bound also overshoots.
            bool exact=d.exact||d.cut==mult(H,d.b);
            check(!d.exact||d.cut>H);
            *it=tighter(d.b,H,exact);
            check(it->last<=d.last);
            std::cerr<<H<<' '<<d.b<<' '<<it->cut<<' '<<it->last<<' '<<it->seed<<' '<<int(exact)<<'\n';
        }
    }
}
