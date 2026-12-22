"""Fast structural checks. Full numerical reproduction is a separate target."""
from pathlib import Path
import gzip

if not __debug__:
    raise RuntimeError("run without -O")


def rows(path):
    opener = gzip.open if path.endswith(".gz") else open
    with opener("results/"+path, "rt", encoding="ascii") as f:
        for line in f:
            yield tuple(map(int, line.split()))


M = 2**18
last = 0
with gzip.open("results/base-bounds.txt.gz", "rt") as f:
    for b in range(2,M+1):
        p,s,t = map(int, next(f).split())
        assert b==p and s==b*(M//b+1) and s<t<=2**43
        last = max(last,t)
    assert not f.readline()

h,prev = M, last+1
records = list(rows("records.txt"))
upper = list(rows("record-checks.txt"))
assert len(records)==len(upper)==27 and records[0][2]==last
for (a,r,t,b,x), (lo,hi,u,refined,exact) in zip(records,upper):
    assert (a,r,t)==(lo,hi,u) and 0<=exact<=refined<=r-1
    assert h==r and 2<=b<=a<=r<t<prev and 0<x<=a
    s=b*(a//b+1)
    for m in range(a+1,s+1):
        x=b*x%m
    assert 0<x<s and x%b==0
    prev,h=t,a-1
assert h==1

start = 2**37+2**26
sweep = list(rows("binary-sweep.txt"))
assert sweep[0] == (start, 5046784*2049-1)
assert len(sweep)==28
work = 0
for i, ((r,n,*_), (s,k,*xs)) in enumerate(zip(sweep,sweep[1:])):
    assert s-r==128<<i and 0<k<=n
    assert len(xs)==(k if k<=32 else 0)
    work += n*((s-r)//2)
assert work==7948251380032
c, b = rows("binary-cuts.txt")
assert (sweep[-1][0], *sweep[-1][2:]) == c and c[0]==154685931392
assert len(c)==32 and len(b)==16 and b[0]==171865800576
assert 7119227658 in c[1:] and 124704529888 in b[1:]
assert Path("results/binary-bridge.txt").read_text().splitlines()[-1] == "row 353617531486 positive 1 witness 2"
s,x=353617531486,2
for i,(r,y,t,z) in enumerate(rows("binary-links.txt")):
    assert (s,x)==(r,y) and s<t and 0<z<t
    s,x=t,z
assert i==100 and s==2071605984629 and x*2==s+1
print("Data shapes, interval endpoints, cut joins, and terminal step agree")
