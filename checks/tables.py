#!/usr/bin/env python3
"""Check the colour-free tables and the orbit counts used before the SAT calls."""
from collections import Counter
from itertools import combinations as choose, permutations, product


def fail_if(bad):
    if bad:
        raise ValueError("table or symmetry check failed")


def parse(group):
    return {frozenset(s) for s in group.split()}


def table():
    data = [
        ("234 015", "01 34", "256", 12),
        ("235 015", "25", "0134", 13),
        ("235 025 014", "25 45 46", "013", 12),
        ("235 025 046", "45", "0236", 13),
        ("235 025 146", "25", "0134", 13),
    ]
    outputs = []
    for triples, omit, cover, count in data:
        D = parse("012 345 016 346 " + triples)
        shadow = {frozenset(p) for t in D for p in choose(t, 2)}
        fail_if(not parse(omit) <= shadow)
        J = shadow - parse(omit)
        fail_if(any(not e.intersection(cover) for e in J))
        fail_if(len(J) != count or len(J)-len(cover) < 9)
        triangles = {frozenset(t) for t in choose("0123456", 3)
                     if all(frozenset(p) in J for p in choose(t, 2))}
        fail_if(not triangles <= D)
        outputs.append((count, len(triangles)))
    # Check the orbit reduction on the two forced partners under
    # permutations of {0,1}, {3,4}, and exchange of the two sides.
    reps = {frozenset(parse(s)) for s in ["234 015", "235 015", "235 025"]}
    fam = set()
    for i, j, k in product(range(2), repeat=3):
        q = ('10' if i else '01') + '2' + ('43' if j else '34') + '56'

        if k:
            q = q[3:6]+q[:3]+'6'
        for pair in reps:
            fam.add(frozenset(frozenset(q[int(x)] for x in t) for t in pair))
    all_pairs = {frozenset([frozenset(('2',)+t),frozenset(('5',)+u)])
                 for t in choose("345", 2) for u in choose("012", 2)}
    fail_if(fam != all_pairs)
    print("Seven-point table:", outputs, len(fam), "partner choices")


def normalize():
    # Q=012, two complementary triples 345,678 and the forbidden tip 9.
    labels = "345678"
    hist = Counter()
    for r in range(2,7):
        for pos in choose(labels,r):
            split = min(len(set(part).intersection(pos)) for part in ["345","678"])
            name = f"H{r}{split}" if r >= 3 else ("M24" if split == 0 else "M25")
            hist[name] += 1
    fail_if(hist != Counter(H63=1,H52=6,H42=9,H41=6,H31=18,H30=2,M24=6,M25=9))
    # K has degree two at a triple. Normalize its two extension
    # points as 3,4 and one disjoint row as 3456.
    rows = set(choose("56789",2)) - {("5","6")}
    seen = set()
    for a in permutations("56"):
        for b in permutations("789"):
            seen.update([tuple(sorted((a[0], b[0]))),tuple(sorted(b[:2]))])
    fail_if(seen != rows)
    # With degree three there are 1, 2 or 3 extensions of 345 in 6789.
    fail_if(sum(1 for h in range(1,4) for _ in choose("6789", h)) != 14)
    print("H cases and M24/M25:", sorted(hist.items()), "M22/M23:", len(seen))


table()
normalize()
