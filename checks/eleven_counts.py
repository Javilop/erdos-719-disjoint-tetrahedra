"""Cross-check eleven.log by edge orbits, plus the two small packings."""
from collections import Counter
from itertools import combinations
from math import factorial, gcd
from pathlib import Path
import sys

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def parts(n, least=1):
    if not n:
        yield ()
    for k in range(least, n+1):
        for c in parts(n-k,k):
            yield (k,) + c

def counts(n):
    total = [0]*(1+n*(n-1)//2)
    for c in parts(n):
        perms = factorial(n)
        for k,r in Counter(c).items():
            perms //= k**r * factorial(r)
        # Rotation of one or two cycles on unordered pairs.
        orbits = []
        for k in c:
            orbits.extend([k]*((k-1)//2))
            if k%2 == 0:
                orbits.append(k//2)
        for k,l in combinations(c,2):
            h = gcd(k,l)
            orbits.extend([k*l//h]*h)
        assert sum(orbits) == len(total)-1
        coeff = [1] + [0]*(len(total)-1)
        for k in orbits:
            for j in range(len(total)-1,k-1,-1):
                coeff[j] += coeff[j-k]
        for j,t in enumerate(coeff):
            total[j] += perms * t
    assert all(t % factorial(n) == 0 for t in total)
    return [t//factorial(n) for t in total]

def check(n, words, expected, forbid=()):
    seen = set(forbid)
    assert len(words.split()) == expected
    for t in words.split():
        a,b,c = sorted(int(d,16) for d in t)
        assert 0<=a<b<c<n
        for e in combinations((a,b,c),2):
            assert e not in seen
            seen.add(e)
    print(f'packing on {n}, size {expected}, verified')

def verify(path):
    rows = [list(map(int,l.split())) for l in Path(path).read_text().splitlines() if l.strip()]
    assert len(rows)==46
    assert [r[0] for r in rows]==list(range(46))
    assert [r[1] for r in rows]==counts(10)
    assert all(k==q+w and 0<=min(q,w)<=k<=t for d,t,k,q,w in rows)
    assert [sum(col) for col in list(zip(*rows))[1:]]==[12005168,5671573,5412683,258890]
    print('graph counts by edge verified via Burnside')
    print('graphs, basic survivors, two phases, weights:',*[sum(z) for z in zip(*rows)][1:])
    check(11,'012 034 056 078 09a 135 146 179 18a 237 248 25a 269 368 457 589 67a',17)
    check(10,'024 035 068 079 126 137 149 158 257 346 478 569',12,[(i,i+1) for i in range(0,10,2)])

if __name__ == '__main__':
    verify(sys.argv[1] if len(sys.argv)>1 else 'eleven.log')
