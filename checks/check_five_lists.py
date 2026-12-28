"""Section 9's d_e = 5 check, by enumerating row cuts.

Enumerate unordered five-tuples of sets directly. For every eligible tuple,
certify all cut inequalities for an integral flow of value 10. The argument
turning this flow into the two SDRs is in ../FIVE-LISTS.md.
"""
from itertools import combinations, combinations_with_replacement
from collections import Counter

def main():
    colours = range(6)
    lists = [frozenset(c) for size in (2, 3) for c in combinations(colours, size)]
    assert len(lists) == 35
    index_sets = [s for size in range(1, 6) for s in combinations(range(5), size)]
    total = min_two = strict = cuts = 0
    by_pairs = Counter()
    for rows in combinations_with_replacement(lists, 5):
        total += 1
        counts = Counter(c for r in rows for c in r)
        if any(counts[c] < 2 for c in colours):
            continue
        min_two += 1
        if not all(len(frozenset.union(*(rows[i] for i in s))) > len(s) for s in index_sets):
            continue
        strict += 1
        n2 = sum(len(r) == 2 for r in rows)
        by_pairs[n2] += 1
        if n2 > 3 or sum(counts[c] == 2 for c in colours) < 3:
            raise ValueError(rows)
        for subset in index_sets:
            degrees = Counter(c for i in subset for c in rows[i])
            cut = 2 * (5-len(subset)) + sum(min(2, n) for n in degrees.values())
            if cut < 10:
                raise ValueError((rows, subset, cut))
            cuts += 1
    print("All multisets", total)
    print("Minimum column multiplicity two", min_two)
    print("With strict Hall too", strict)
    print("Eligible multisets by number of two-lists", sorted(by_pairs.items()))
    print("Nonempty row subsets checked", cuts)
    if (total, min_two, strict, cuts) != (575757, 22717, 22227, 22227 * 31) or dict(by_pairs) != {0:5592, 1:10185, 2:5580, 3:870}:
        raise ValueError("Counts differ from the five-list note")

if __name__ == '__main__':
    main()
