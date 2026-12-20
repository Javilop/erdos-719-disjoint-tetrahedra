# The checks for fourteen points

Run in this directory with Bash, C++17 (GCC or Clang, assertions enabled), Python 3.10 or later, Node.js 18 or later, nauty 2.9.3 (`geng`) and CaDiCaL 2.1.2 (`cadical`). Both formula generators use only the standard library. The replay programs accept plain DIMACS and the positive-hint text LRAT format produced by this invocation. Allow 3 GB of free space to retain all generated proofs.

## Local graph and triple checks

```bash
set -eo pipefail
out=$(mktemp -d)
for name in six-local projection-graphs fourteen-profile six-rup fourteen-rup
do
    c++ -std=c++17 -O3 "$name.cpp" -o "$out/$name"
done
"$out/six-local"
node projection-triples.js
for n in 5 6 7 8 9 10
do
    geng -q "$n" | "$out/projection-graphs"
done
for n in 5 6 7 8 9
do
    geng -q "$n"
done | "$out/fourteen-profile" > "$out/profile.txt"
python3 -B -c 'import fourteen; print(fourteen.table)' | diff -u "$out/profile.txt" -
```

The list enumeration checks its own counts. They are `regular=10617568 exceptional=1 triangle=1337724 tight=575757 assignments=22227`. The triple search checks the three surviving degree profiles and reports 1, 3, 12, 60, 348 and 2506 systems of one to six triples. The graph loops read all graphs without a connectivity filter. Feed each order separately to the projection test, and concatenate orders five through nine for the profile. The profile reports 288248 graphs, 87774 after the initial filters. Its output must match the table exactly. The projection counts below give order, input count, number selected and three test counters.

```text
5 34 2 2 0 0
6 156 3 3 0 0
7 1044 491 33 57 0
8 12346 7430 95 282 0
9 274668 180495 30566 0 39383
10 12005168 7010106 0 0 7010044
```

For orders five through nine the last three entries count tests with thresholds two, three and four after the reduction test. At order ten the last entry counts successes at threshold three before the reduction test.

## Formula generation and two replays

Continue in the same shell. The Python generators emit the input clauses without consulting the solver. The exit code 20 is checked before running both replays. The first implementation reads text streams and uses separate clause vectors. The second uses a buffered parser and flat literal storage. Both check every derived clause and require a derivation of the empty clause.

```bash
for t in 1 2 3 4 5 6 H63 H52 H42 H41 H31 H30 M40 M33 M32 M31 M25 M24 M23 M22 M21 M10
do
    case "$t" in
        [1-6]) src=six-lists.py ;;
        *) src=fourteen.py ;;
    esac
    python3 -B "$src" "$out/$t.cnf" "$t"
    status=0
    cadical --lrat --no-binary "$out/$t.cnf" "$out/$t.lrat" > "$out/$t.out" || status=$?
    test "$status" -eq 20
    "$out/six-rup" "$out/$t.cnf" "$out/$t.lrat" > "$out/$t.log"
    "$out/fourteen-rup" "$out/$t.cnf" "$out/$t.lrat" | diff -u "$out/$t.log" -
    printf '%s ' "$t"
    cat "$out/$t.log"
done
```

The following counts are from the reference run. Proof lengths and propagation counts depend on the solver build. The two checkers must agree on each proof.

| Case | Variables | Initial clauses | Derived clauses | Hints used |
|---|---:|---:|---:|---:|
| 1 | 3756 | 15964 | 26021 | 456547 |
| 2 | 3756 | 15970 | 7773 | 194753 |
| 3 | 3756 | 15976 | 5672 | 49999 |
| 4 | 3756 | 15991 | 4980 | 22174 |
| 5 | 3756 | 15959 | 153008 | 5728332 |
| 6 | 3868 | 16801 | 41237 | 790810 |
| H63 | 15374 | 155901 | 225256 | 1376745 |
| H52 | 15254 | 155421 | 250494 | 1672072 |
| H42 | 15134 | 154701 | 581969 | 4744111 |
| H41 | 15134 | 154701 | 570400 | 4625112 |
| H31 | 15134 | 154821 | 1255243 | 15967269 |
| H30 | 15134 | 154821 | 1157245 | 12974744 |
| M40 | 15296 | 169573 | 978134 | 10185348 |
| M33 | 15296 | 169576 | 458679 | 3458109 |
| M32 | 15296 | 186376 | 620530 | 5668856 |
| M31 | 15296 | 194776 | 1072675 | 12760566 |
| M25 | 15296 | 173812 | 1020074 | 17572935 |
| M24 | 15296 | 173812 | 863782 | 10819404 |
| M23 | 15296 | 169572 | 1032702 | 21070676 |
| M22 | 15296 | 169572 | 888153 | 17799242 |
| M21 | 15296 | 232571 | 834624 | 11724109 |
| M10 | 15296 | 170110 | 279221 | 2788943 |
