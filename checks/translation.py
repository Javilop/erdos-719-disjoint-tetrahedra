"""Audit the direction needed for refutation in Sections 9 and 11.

Construct a dictionary of justified implications without calling the original
clause or counter constructors. A case witness assigns an integer to each
quantity, including partial sums. A positive literal at index t says >= t.
The initial clauses are read back from DIMACS, one at a time. Every one
must have an entry. Repeats and unused implications are harmless.

Inputs: the two generators (only for their output and variable names), the
pair-profile table (separately regenerated in the graphs job), and the list
of original formula digests. The combinatorial premises of the dictionary
are stated in CHECKING.md. These premises are not proved by this program.
"""
from collections import Counter
from hashlib import sha256
from itertools import combinations as choose, product
from pathlib import Path
import re
import runpy
import tempfile

ROOT = Path(__file__).resolve().parents[1]
CASES = "1 2 3 4 5 6 H63 H52 H42 H41 H31 H30 M40 M31 M32 M33 M21 M22 M23 M24 M25 M10".split()


def require(condition, detail):
    if not condition:
        raise ValueError(detail)


def subsets(U, k):
    return [frozenset(s) for s in choose(sorted(U), k)]


def code(S):
    return sum(2 ** v for v in S)


def points(digits):
    return frozenset(map(int, digits))


class Quantity:
    """A mathematically assigned value, observed only at these thresholds."""
    def __init__(self, vector, meaning, upper):
        self.v = tuple(vector)
        self.meaning = meaning
        self.upper = upper
        require(0 < len(self.v) <= upper, (meaning, upper))

    def __call__(self, t):
        require(1 <= t <= len(self.v), (self.meaning, t))
        return self.v[t-1]


class Rules:
    def __init__(self, formula):
        self.ids = formula.ids
        require(set(self.ids.values()) == set(range(1, len(self.ids)+1)), 'variable map')
        self.used = set()
        self.by_clause = {}
        self.case_checks = []
        self.falsum = 0

    def name(self, *key):
        var = self.ids[key]
        require(var not in self.used, ('two assigned meanings', key))
        self.used.add(var)
        return var

    def flags(self, name, objects):
        return {s: self.name(name, code(s)) for s in objects}

    def allow(self, label, *clause):
        self.by_clause.setdefault(tuple(sorted(set(clause))), label)

    def forces(self, label, given, *options):
        """Under all signed hypotheses, at least one signed option holds."""
        self.allow(label, *(-v for v in given), *options)

    def free(self, name, objects, cap):
        """Monotonicity is immediate under the assigned integer meaning."""
        result = {}
        for s in objects:
            q = Quantity([self.name(name, code(s), i) for i in range(1, cap+1)],
                         (name, s), cap)
            for i in range(1, cap):
                self.forces('integer thresholds', [q(i+1)], q(i))
            result[s] = q
        return result

    def add_counts(self, left, right, out):
        """A single rule for both prefix and binary counters.

        For i+j=t, counts >= i and >= j imply sum >= t.
        Counts <= i and <= j imply sum < t+1. A vacuous upper premise
        is omitted only at the *true* maximum, not at a truncated cap.
        """
        require(left.upper + right.upper == out.upper, out.meaning)
        for t in range(1, len(out.v)+1):
            if t > 1:
                self.forces('integer thresholds', [out(t)], out(t-1))
            for a in range(max(0, t-right.upper), min(t, left.upper)+1):
                b = t-a
                lower = ([left(a)] if a else []) + ([right(b)] if b else [])
                self.forces('sum lower', lower, out(t))
            for a in range(max(0, t-1-right.upper), min(t-1, left.upper)+1):
                b = t-1-a
                upper = ([left(a+1)] if a < left.upper else []) + (
                    [right(b+1)] if b < right.upper else [])
                self.forces('sum upper', [out(t)], *upper)
                # The prefix implementation sometimes retains a redundant
                # stronger alternative on the same left count.
                if a + 2 <= len(left.v):
                    self.forces('sum upper', [out(t)], *upper, left(a+2))

    def prefix(self, key, values, cap):
        for size, x in enumerate(values, 1):
            q = Quantity([self.name('ge', key, size-1, i)
                          for i in range(min(size, cap))], (key, size), size)
            unit = Quantity([x], 'summand', 1)
            if size == 1:
                self.forces('sum lower', [x], q(1))
                self.forces('sum upper', [q(1)], x)
            else:
                self.add_counts(previous, unit, q)
            previous = q
        return previous

    def total(self, tag, ground, values, cap, pos=1):
        if len(values) == 1:
            return Quantity(values, 'summand', 1)
        key = (tag, code(ground))
        q = Quantity([self.name('cnt', key, pos, i)
                      for i in range(1, min(cap, len(values))+1)],
                     (tag, ground, pos), len(values))
        split = len(values)//2
        a = self.total(tag, ground, values[:split], cap, 2*pos)
        b = self.total(tag, ground, values[split:], cap, 2*pos+1)
        self.add_counts(a, b, q)
        return q

    def control(self, *literals):
        self.case_checks.append(literals)

    def justification(self, row):
        # Drop the negation of the separately required true constant.
        # Sorting and idempotence are the only other normalizations.
        return self.by_clause.get(tuple(sorted(set(row)-{self.falsum})))

    def inspect(self, cnf, case, expected_digest):
        require(self.used == set(self.ids.values()), (case, "unused variable"))
        tally = Counter()
        seen = 0
        reverse = {v: k for k, v in self.ids.items()}
        with cnf.open('r', encoding='ascii') as f:
            p, mode, n, m = f.readline().split()
            require((p, mode, int(n)) == ('p', 'cnf', len(self.ids)), 'header')
            for i, line in enumerate(f, 1):
                row = list(map(int, line.split()))
                require(row.pop() == 0 and row and 0 not in row, (case, i, 'format'))
                tag = self.justification(row)
                if tag is None:
                    meaning = [(x > 0, reverse[abs(x)]) for x in row]
                    raise ValueError((case, i, 'no justification', meaning))
                tally[tag] += 1
                seen += 1
        require(seen == int(m), 'clause count')
        require(sha256(cnf.read_bytes()).hexdigest() == expected_digest, (case, "DIMACS changed"))
        for bad in self.case_checks:
            require(all(abs(x) in self.used for x in bad), 'unrecognised control variable')
            require(self.justification(bad) is None, (case, 'control', bad))
        print(case, n, m, 'clauses assigned,', len(self.case_checks), 'changes rejected', flush=True)
        return tally


def eight(a, c):
    """Proposition 21. Singletons, pairs and triples here are sets of labels."""
    U = frozenset(range(8))
    V, F, T = (subsets(U, i) for i in (1, 2, 3))
    E, small, large = (a.flags(t, T) for t in ('E', 'L', 'H'))
    missing, marked = (a.flags(t, F) for t in ('I', 'P'))
    D = {v: a.prefix(code(v), [E[t] for t in T if v <= t], 17) for v in V}
    for v in V:
        a.allow('six: point cover', D[v](8))
    for f in subsets(U, 5):
        a.allow('five points', *(E[t] for t in subsets(f, 3)))
    for t in T:
        a.forces('six: list sizes', [small[t]], E[t])
        a.forces('six: list sizes', [large[t]], E[t])
        a.forces('six: list sizes', [small[t]], -large[t])

    paired = c if c <= 4 else 0
    absent = [frozenset((2*i, 2*i+1)) for i in range(paired)]
    # Sort inside every pair, then sort the pairs by their first entry.
    groups = ([V[2*i:2*i+2] for i in range(paired)] +
              [V[:2*paired:2], V[2*paired:]]) if paired else [V[:3], V[3:]]
    for group in groups:
        for x, y in zip(group, group[1:]):
            for h in range(9, 18):
                a.forces('six: sorted degrees', [D[x](h)], D[y](h))
    for e in F:
        incident = [t for t in T if e <= t]
        a.allow('six: absent matching', missing[e] if e in absent else -missing[e])
        if e in absent:
            for t in incident:
                a.allow('six: absent matching', -E[t])
        d, l, h = (a.prefix(code(e)+offset, [state[t] for t in incident], 6)
                   for offset, state in ((0, E), (256, small), (512, large)))
        a.allow('six: strict Hall', -d(6))
        a.forces('six: incidence bound', [d(5), -h(1)], -l(4))
        for v in subsets(e, 1):
            for r in range(2, 6):
                a.forces('six: marked packing', [marked[e], d(r)], D[v](6+2*r))
                if r >= 4:
                    a.forces('six: short packing', [-h(1), d(r)], D[v](6+2*r))
        a.forces('six: at mark', [marked[e]], d(1))
        for t in incident:
            a.forces('six: at mark', [marked[e]], -large[t])
        for t in subsets(U-e, 3):
            u = U-e-t
            pair = [E[t], E[u], -missing[e]]
            a.forces('six: split', pair, marked[e])
            a.forces('six: split', pair, -large[t])
            a.forces('six: triangle', pair+[-small[t]], d(2))
            a.forces('six: triangle', pair+[-small[t]], -l(1))

    t0 = points('012')
    if c == 5:
        a.allow('six: size two pivot', small[t0])
    if c == 6:
        first, rest = a.flags('C', T), a.flags('B', T)
        a.allow('six: bipartition', E[t0])
        a.allow('six: bipartition', first[t0])
        a.allow('six: bipartition', *rest.values())
        for t in T:
            a.allow('six: bipartition', -small[t])
            a.forces('six: bipartition', [first[t]], E[t])
            a.forces('six: bipartition', [rest[t]], E[t])
            a.forces('six: bipartition', [rest[t]], -first[t])
            a.forces('six: bipartition', [E[t]], first[t], rest[t])
            for u in subsets(U-t, 3):
                a.forces('six: equal disjoint lists', [first[t]], -rest[u])
    a.control(-D[V[0]](8))
    a.control(-small[t0], large[t0])
    a.control(-missing[F[0]] if paired else missing[F[0]])
    a.control(-D[V[0]](2), -D[V[0]](1))


def tables(text):
    """Read columns as (degree, exterior colours), independently of T in fourteen.py."""
    out = {}
    for line in text.splitlines():
        p, r, *vs = map(int, line.split())
        require(len(vs) == 25 and (p, r) not in out, 'profile width or repeated row')
        out[p, r] = {}
        for (d, b), j in zip(product(range(1, 6), range(5)), vs):
            require(j == 40 or max(d-3, 0) <= j <= d*(d-1)//2, 'profile value')
            out[p, r][d, b] = j
    require(set(out) == set(product(range(11, 15), range(4))), 'profile rows')
    for (p, r), row in out.items():
        for key, j in row.items():
            if p < 14:
                require(j >= out[p+1, r][key], 'profile p')
            if r < 3:
                require(j <= out[p, r+1][key], 'profile R')
    return out


def ten(a, case, profile):
    """Proposition 23. K is the four-face closure of E on Y."""
    Y = frozenset(range(10))
    V, F, T, BAGS = (subsets(Y, i) for i in (1, 2, 3, 4))
    E, K = a.flags('E', T), a.flags('K', BAGS)
    true = a.name('true')
    a.allow('true constant', true)
    a.falsum = -true
    high = case.startswith('H')
    Q = points('012')
    Z = Y-Q
    m, h = map(int, case[1:])
    P = a.free('P', V, 3)  # z = min(p-11, 3)
    H, G = a.free('H', V, 6), a.free('G', V, 10)
    L, W = a.free('L', T, 3), a.free('W', T, 3)
    B, R = a.free('B', F, 4), a.free('R', F, 3)
    J = {v: a.total('J', v, [K[b] for b in BAGS if v <= b], 7) for v in V}
    D = {v: a.total('D', v, [E[t] for t in T if v <= t], 36) for v in V}
    d = {e: a.total('d', e, [E[t] for t in T if e <= t], 8) for e in F}
    j = {e: a.total('j', e, [K[b] for b in BAGS if e <= b], 10) for e in F}
    k = {t: a.total('k', t, [K[t|v] for v in V if v.isdisjoint(t)],
                    max(5, m+1)) for t in T}

    for f in subsets(Y, 5):
        a.allow('five points', *(E[t] for t in subsets(f, 3)))
    for e in F:
        a.allow('ten: no pair transversal', *(K[b] for b in subsets(Y-e, 4)))
    for v in V:
        a.allow('ten: deletion of four', J[v](7))
        for x in subsets(Y-v, 1):
            a.allow('ten: point transversal', *(K[v|t] for t in subsets(Y-v-x, 3)))
    for b in BAGS:
        faces = [E[t] for t in subsets(b, 3)]
        a.forces('ten: fullness', faces, K[b])
        for z in faces:
            a.forces('ten: fullness', [K[b]], z)
        for u in subsets(Y-b, 4):
            a.forces('ten: intersecting', [K[b]], -K[u])
        for t in subsets(Y-b, 3):
            a.forces('ten: complement', [K[b], E[t]], -E[Y-b-t])

    # Normal forms. The case name describes sets, not DIMACS indices.
    def specify(*present):
        for word in present:
            a.allow('ten: distinguished rows', K[points(word)])

    def star(t, outside):
        for v in subsets(Y-t, 1):
            x = K[t|v]
            a.allow('ten: exact star', x if v <= outside else -x)

    if high or case in ('M24', 'M25'):
        for b in subsets(Z, 4):
            a.allow('ten: transversal Q', -K[b])
        a.allow('ten: distinguished triples', E[points('345')])
        a.allow('ten: distinguished triples', E[points('678')])
        if high:
            star(Q, points('345'[:h]+'678'[:m-h]))
        else:
            star(Q, points('67' if case == 'M24' else '36'))
    elif case == 'M10':
        specify('0123', '0456')
    elif m == 2:
        specify('0123', '0124', '3456')
        if case in ('M22', 'M23'):
            specify('3457' if case == 'M22' else '3478')
    else:
        specify('3456', *('012'+x for x in '3456'[:m]))
        if m == 3:
            star(points('345'), points('6789'[:h]))

    for t in T:
        avoid = subsets(Y-t, 4)
        limit = max(m, 4) if high else m
        a.allow('ten: multiplicity', -k[t](limit+1))
        if high and m == 3:
            a.forces('ten: transversal maximum', [k[t](4)], *(K[b] for b in avoid))
        if not high:
            a.forces('ten: transversal maximum', [k[t](3)], *(K[b] for b in avoid))
        if case in ('M24', 'M25'):
            for b in avoid:
                a.forces('ten: all doubles cover', [k[t](2)], -K[b])
        if case == 'M21':
            for b, c in choose(avoid, 2):
                if len(b & c) >= 2:
                    a.forces('ten: unique avoiding row', [k[t](2), K[b]], -K[c])
        if case in ('M31', 'M32'):
            for u in subsets(Y-t, 3):
                for ext in subsets(Y-t-u, h+1):
                    a.forces('ten: maximum avoiding count', [k[t](3)],
                             *(-K[u|x] for x in subsets(ext, 1)))

        # Active triples have at least two extensions. The small pair
        # graphs in Section 11 improve these lower bounds to 3 or 4.
        for r in (1, 2):
            a.forces('ten: extensions', [E[t], -k[t](r)], L[t](3-r))
        for e in subsets(t, 2):
            need = [E[t], -d[e](3)]
            a.forces('ten: small pair graph', need, L[t](2))
            a.forces('ten: small pair graph', need+[-k[t](1)], L[t](3))
            for v in subsets(e, 1):
                a.forces('ten: complete pair graph', need+[-P[v](1)], L[t](3))
            for r in (1, 2, 3):
                a.forces('ten: colours', [L[t](r)], B[e](r))
                a.forces('ten: pair maximum', [W[t](r)], R[e](r))
        for u in subsets(Y-t, 3):
            for r in (1, 2, 3):
                a.forces('ten: triple maximum', [L[t](r), K[Y-t-u]], W[u](r))
        for v in subsets(t, 1):
            for r, s in ((1, 1), (3, 2)):
                a.forces('ten: full point', [W[t](r)], H[v](s))

    for e in F:
        x, y = subsets(e, 1)
        for b in range(1, 5):
            a.forces('ten: nonempty', [B[e](b)], d[e](1))
        for z in range(6, 9):
            a.forces('ten: tree', [d[e](z)], j[e](z-3))
        if case == 'M10':
            a.allow('M10: matching', -d[e](7))
            a.allow('M10: matching', -j[e](4))
            for s in (1, 2, 3):
                a.forces('M10: matching', [j[e](s)], d[e](2*s))
            for z in (4, 5, 6):
                a.forces('M10: induced graph', [d[e](z)], j[e](max(2, z-3)))
        for v in (x, y):
            a.forces('ten: degree six', [d[e](6), -d[e](7), -j[e](5)], P[v](2))
            if case == 'M10':
                a.forces('M10: packing', [d[e](6)], P[v](2))
                a.forces('M10: packing', [d[e](5), -d[e](6)], P[v](3))
            # G_v >= d_e - b_e. Taking b_e <= 4 costs no premise.
            for z, b in product(range(1, 9), range(5)):
                if z > b:
                    require_b = [-B[e](b+1)] if b < 4 else []
                    a.forces('ten: star gain', [d[e](z)]+require_b, G[v](z-b))
            # Enumerated lower bound on j at exact (d,b), R>=r, p<=p0.
            for (p0, r), row in profile.items():
                for (z, b), lower in row.items():
                    if not lower:
                        continue
                    given = [d[e](z), -d[e](z+1)]
                    if r:
                        given.append(R[e](r))
                    if p0 < 14:
                        given.append(-P[v](p0-10))
                    if b:
                        given.append(B[e](b))
                    if b < 4:
                        given.append(-B[e](b+1))
                    # An impossible profile has no conclusion.
                    conclusions = [] if lower == 40 else [j[e](lower)]
                    a.forces('ten: pair profiles', given, *conclusions)
        for r, b in product(range(1, 4), range(2, 5)):
            # An A-pair must contain all r forced colours.
            possible = sum(points('012'[:r]) <= edge for edge in subsets(range(4), 2))
            needed = len(subsets(range(b), 2)) - possible
            for cut in range(needed):
                a.forces('ten: full pair', [R[e](r), B[e](b), -H[x](cut+1)], H[y](needed-cut))

    for v in V:
        if high and v <= Z:
            local = a.total('H', v, [E[t] for t in subsets(Z, 3) if v <= t], 10)
            a.allow('H: cover with Q', local(2))
            for z in range(1, 4):
                a.forces('H: cover with Q', [P[v](z)], local(2+2*z))
        for x, y in choose(subsets(Y-v, 1), 2):
            f, g = v|x, v|y
            a.allow('ten: inactive matching', d[f](1), d[g](1))
            for i, j0 in product((7, 8), repeat=2):
                a.forces('ten: cut gain', [d[f](i), d[g](j0)], G[v](i+j0-10))
        for z, r, q in product(range(4), range(7), range(11)):
            premise = [u(i) for u, i in ((P[v], z), (H[v], r), (G[v], q)) if i]
            bound = 17 + 2*z + r + q
            a.forces('ten: cut cover', premise, *([D[v](bound)] if bound <= 36 else []))
        if high:
            continue

        # The repeated inputs are intentional: hp counts H_v + 2 z_v.
        hp = a.total('hp', v, list(H[v].v) + [bit for bit in P[v].v for _ in range(2)], 12)
        for x in [frozenset()] + subsets(Y-v, 1):
            tight = a.name('tight', code(v), code(x))
            for saving in range(5 if x else 1):
                for i in range(13):
                    given = [-D[v](18+i+saving)]
                    if saving:
                        given.append(d[v|x](4+saving))
                    if i:
                        given.append(hp(i))
                    a.forces('M: tight cover', given, tight)
            for t in T:
                if v <= t and t.isdisjoint(x):
                    base = [tight, E[t]]
                    no_row = [-K[t|x]] if x else []
                    a.forces('M: one private triple', base+no_row, L[t](1))
                    a.forces('M: two private triples', base+[-P[v](2)], L[t](1))
                    a.forces('M: two private triples', base+[-P[v](2)]+no_row, L[t](2))
    a.control(-J[V[0]](7))
    a.control(-K[points('0123')], E[points('456')])
    a.control(-L[Q](2), B[points('12')](3))
    a.control(-W[Q](1), H[V[0]](2))
    a.control(-d[F[0]](8), j[F[0]](6))
    a.control(-P[V[0]](1), D[V[0]](20))


def representatives():
    """Disjoint triples in Section 9, all lists and all possible J edges."""
    colours = range(6)
    pairs = subsets(colours, 2)
    lists = [s for i in range(2, 7) for s in subsets(colours, i)]
    tests = viable = 0
    for A, B in product(lists, repeat=2):
        # If J has edge f, the two lists outside f cannot have distinct reps.
        pool = [f for f in pairs if not any(x != y for x in A-f for y in B-f)]
        tests += len(pairs)
        if len(pool) < 2:
            continue
        viable += 1
        require(max(len(A), len(B)) <= 3, 'long list')
        require(any(all(c & f for f in pool) for c in pairs), 'two-colour cover')
        if len(A) == 3:
            require(B <= A and all(f <= A for f in pool), 'triangle')
    print('List tests', tests, 'ordered pairs allowing at least two edges', viable)


def normal_forms():
    """Orbit parameters after choosing the distinguished objects in the text."""
    left, right = points('345'), points('678')
    # A transversal Q leaves two disjoint triples. After excluding 9,
    # only the two intersection sizes up to exchange remain.
    H = {(r, min(len(s & left), len(s & right)))
         for r in range(3, 7) for s in subsets(left|right, r)}
    require(H == {(6, 3), (5, 2), (4, 2), (4, 1), (3, 1), (3, 0)}, 'H')
    doubles = {min(len(s & left), len(s & right)) for s in subsets(left|right, 2)}
    require(doubles == {0, 1}, 'M24/M25')
    # After extensions 3,4 have been fixed, any two distinct avoiding
    # rows add distinct pairs on the remaining five points.
    ways = Counter(len(u & v) for u, v in choose(subsets(points('56789'), 2), 2))
    require(ways == {1: 30, 0: 15}, 'M22/M23')
    # M10, contrary case of pairwise intersections of size at least two.
    # An exterior row chooses one element per pair. Relative to a fixed
    # row with another exterior point there are four possible choices.
    triples = list(product('01', '23', '45'))
    for t in triples:
        require(sum(len(set(t) & set(u)) >= 2 for u in triples) == 4, 'M10')
    print('H and M orbit counts checked after the choices in Section 11.')


def run():
    require(__debug__, 'keep Python assertions enabled for upstream programs')
    source = ROOT/'checks'
    small = runpy.run_path(str(source/'six-lists.py'))
    big = runpy.run_path(str(source/'fourteen.py'))
    profile = tables(big['table'])
    records = re.findall(r'\]\s+(\w+) (\d+) ([0-9a-f]{64}) RUP verified, original (\d+),',
                         (ROOT/'logs/sat.txt').read_text(encoding='ascii'))
    require(len(records) == len(CASES) and set(k for k, *_ in records) == set(CASES),
            'formula log')
    representatives()
    normal_forms()
    counts = Counter()
    changes = 0
    with tempfile.TemporaryDirectory() as work:
        path = Path(work)/'input.cnf'
        for case, n, digest, m in records:
            if case.isdigit():
                f = small['build'](int(case))
                audit = Rules(f)
                eight(audit, int(case))
            else:
                f = big['build'](case)
                audit = Rules(f)
                ten(audit, case, profile)
            require((len(f.ids), len(f.c)) == (int(n), int(m)), ('log counts', case))
            f.write(path)
            counts.update(audit.inspect(path, case, digest))
            changes += len(audit.case_checks)
            del f, audit
    for tag in sorted(counts):
        print(f'{tag:36} {counts[tag]:9d}')
    require(sum(counts.values()) == sum(int(m) for *_, m in records), 'total')
    print('Checked', len(records), 'formulas,', sum(counts.values()),
          'clauses and', changes, 'negative controls.')


if __name__ == '__main__':
    run()
