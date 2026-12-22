"""Brute-force the small record function and compare both search and data."""
from pathlib import Path
import sys


def rows(path):
    return [tuple(map(int, line.split())) for line in Path(path).read_text().splitlines()]


def brute(max_n):
    prefix = [0]*(max_n+1)
    for b in range(2, max_n+1):
        memo = {}
        for n in range(b, max_n+1):
            for seed in range(1, n+1):
                trail = []
                m, z = n, seed
                while z and (m, z) not in memo:
                    if m > 100_000:
                        raise ArithmeticError("test run exceeded independent cutoff")
                    trail.append((m, z))
                    m += 1
                    z = b*z % m
                t = memo.get((m, z), m)
                for key in trail:
                    memo[key] = t
                prefix[n] = max(prefix[n], t)
    for n in range(2, max_n+1):
        prefix[n] = max(prefix[n-1], prefix[n])
    return prefix


def curve(path, m):
    values = [0]*(m+1)
    for a,h,t,_,_ in rows(path):
        for i in range(a, min(m,h)+1):
            assert not values[i]
            values[i] = t
    return values


def table(path, m):
    states = {}
    for b, s, t, chosen in rows(path):
        assert b not in states and s == b*(1+m//b)
        results = []
        for seed in range(b,s,b):
            y, i = seed, s
            while y and i<100_000:
                i += 1
                y = b*y % i
            assert y == 0
            results.append((i, -seed))
        assert max(results) == (t,-chosen)
        states[b] = True
    assert set(states) == set(range(2,m+1))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run without -O")
    m = int(sys.argv[1])
    table("build/direct-small.txt", m)
    assert brute(m) == curve("build/small-curve.txt", m) == curve("results/records.txt", m)
    print("All bases, launches and residues through", m, "agree with both tables")
