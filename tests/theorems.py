"""Small exhaustive integer tests independent of the Lean proof scripts."""
from collections import Counter
from math import isqrt


def run(b, n, z, h):
    for m in range(n+1, n+h+1):
        z = b*z % m
    return z


def least(b):
    return next((d for d in range(2, isqrt(b)+1) if b % d == 0), b)


def cuts():
    count = 0
    for b in range(2, 45):
        for n in range(1, 150):
            s = (n//b+1)*b
            actual = {run(b, n, z, s-n) for z in range(n+1)}
            allowed = set(range(0, s, b))
            assert actual <= allowed
            if least(b) == b:
                assert actual == allowed
            count += 1
    assert {run(4, 16, z, 4) for z in range(17)} == {0, 4, 8, 12}
    print(count, "next-multiple images checked")


def composites():
    cases = direct = 0
    for b in range(4, 101):
        d = least(b)
        if b == d:
            continue
        for u in (1, 2, 3):
            s = d*b**d*u
            q = s//b
            n = s-d-1
            if s <= 500_000:
                image = {run(b, n, z, d+1) for z in range(n+1)}
                direct += 1
            for v in range(1, d*u):
                y = b**d*v
                # Independently solve the last step, then undo the coprime
                # steps. All values at S-d must be multiples of d.
                prev = set(range(y//b, s-1, q))
                for m in range(s-1, s-d, -1):
                    inv = pow(b, -1, m)
                    prev = {inv*x % m for x in prev}
                    prev.discard(m-1)
                ok = any(x % d == 0 for x in prev)
                assert ok == (v % d == 0)
                if ok:
                    z = q*(v//d) % (n+1)
                    assert run(b, n, z, d+1) == y
                if s <= 500_000:
                    assert (y in image) == ok
                cases += 1
    print(cases, "composite endpoints checked by inversion and", direct, "full images enumerated")


def translation():
    cases = 0
    for b in range(2, 8):
        for h in range(6):
            period = b**h
            loss = sum(b**i for i in range(1, h+1))
            for n in range(1, 151):
                values = [run(b, n, z, h) for z in range(n)]
                counts = Counter(values)
                for y in range(n+h):
                    diff = counts[y]-counts[y+period]
                    assert diff >= 0
                    if y+period+loss <= n+h:
                        assert diff == (y+period+loss == n+h)
                for z, y in enumerate(values):
                    for step in (1, 2, 5):
                        if y+step*period+loss < n+h:
                            assert z+step < n and values[z+step] == y+step*period
                        if y >= step*period:
                            assert z >= step and values[z-step] == y-step*period
                cases += 1
    print(cases, "normalized seed sets checked")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run without -O")
    cuts()
    composites()
    translation()
