// Independent verifier for a proposed list of record intervals.
// Reads the per-base upper bounds on stdin. Does not use any of the search
// algorithm's checkpoints, inverse steps, witnesses at cuts or refinements.
#include <algorithm>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
using U = std::uint64_t;
static void require(bool ok) {
    if (!ok) throw std::runtime_error("invalid input or failed bound");
}
constexpr U limit = U(1) << 43;

// Simulate all positive states at row h (step 1) or its next multiple
// (step b). Return the last zero, or 0 if the test by 'end' failed.
static U bound(U b, U h, U end, bool all) {
    U step = all ? 1 : b, row = all ? h : h - h%b + b;
    if (row >= end) return 0;
    std::vector<U> v;
    for (U z = step; z <= h; z += step) v.push_back(z);
    U last = 0;
    while (!v.empty() && row < end) {
        U stop = std::min(end, row + 7 + row / (1 + v.size()));
        std::size_t kept = 0;
        for (U x : v) {
            U j = row;
            while (x && j < stop) {
                ++j;
                x = (b*x) % j;
            }
            if (x) v[kept++] = x;
            else last = std::max(last,j);
        }
        row = stop;
        v.resize(kept);
        std::sort(v.begin(),v.end());
        v.erase(std::unique(v.begin(),v.end()),v.end());
    }
    return v.empty() ? last : 0;
}

int main(int argc, char **argv) {
    if (argc != 3) {
        std::cerr << "usage: check_records M records.txt < bounds.txt\n";
        return 2;
    }
    U M = std::stoull(argv[1]);
    require(2 <= M && M < (U(1)<<20));
    std::vector<U> upper(M+1,0);
    for (U i=2; i<=M; ++i) {
        U b,s,t;
        require(bool(std::cin >> b >> s >> t));
        require(i==b && s==M-M%b+b && t>s && t<=limit);
        upper[i]=t;
    }
    std::string extra;
    require(!(std::cin >> extra));
    std::ifstream records(argv[2]);
    U hi=M, prev=limit+1;
    while (hi>1) {
        U n,h,t,b,x;
        require(bool(records >> n >> h >> t >> b >> x));
        require(hi==h && n<=h && 2<=b && b<=n && 0<x && x<=n && h<t && t<prev);
        // Replay the lower witness, stopping at its *first* zero.
        U m=n;
        while (x && m<t) {
            ++m;
            x=(b*x)%m;
        }
        require(m==t && !x);
        // Upper bounds valid at hi also cover every smaller prefix.
        U refinements=0, exact=0;
        for (U p=2; p<=hi; ++p) {
            if (upper[p]<=t) continue;
            ++refinements;
            U u=bound(p,hi,t,false);
            if (!u) {
                ++exact;
                u=bound(p,hi,t,true);
            }
            require(u && u<=t);
            upper[p]=u;
        }
        std::cout << n << ' ' << h << ' ' << t << ' ' << refinements << ' ' << exact << std::endl;
        prev=t;
        hi=n-1;
    }
    require(hi==1 && !(records >> extra));
}
