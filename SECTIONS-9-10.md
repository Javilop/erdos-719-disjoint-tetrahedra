# Reproducing Sections 9 and 10

The [article](paper.pdf), [source](paper.tex) and [original verifier](verify.py) are unchanged from revision `d7d26323`. The supplements give a second way to check two parts of the argument. All references to the paper below use its original numbering.

| Result | Written argument | Computation used in this route |
|---|---|---|
| Proposition 21, Section 9 | [Local bounds](SIX-LOCAL.md) followed by [the argument on eight points](SIX-GLOBAL.md) | None for the replacement of the local searches and six formulas |
| Lemma 22, Section 10 | [Initial bounds](paper.tex#L1704-L1745), [three profiles](PROJECTION-PROFILES.md), [final packing](paper.tex#L1815-L1845) | [Small induced graph restrictions](checks/projection-direct.cpp) |
| Proposition 23, Section 11 | [The original deductions](paper.tex#L1851-L2119) | The original pair-profile table and sixteen SAT cases |

These are local substitutions within the proof. The [earlier inputs](CHECKING.md) and the [two successive matchings test](paper.tex#L1526-L1551) are still needed. The new notes and program do not change the scope of the Lean formalization.

## 1. Section 9 by hand

1. Start with the [assumptions and definitions](paper.tex#L1514-L1590). In the application, the minimal family on fourteen points has no three vertex-disjoint rows. Every five points contain an active triple by [Theorem 12](paper.tex#L738-L741). The point links satisfy the stated packing and cover bounds.
2. Read [SIX-LOCAL.md](SIX-LOCAL.md). Begin the split argument with lists of sizes two through six. It forces short lists and a two-point cover of the colour graph at every marked pair. The packing bound for degrees two and three is needed only there. The paper's stronger assertion for some unmarked pairs at these degrees is outside this proof. For the seven reductions in the last table, check that each word matches five different colours to the rows and that every other edge meets one of the five paid vertices.
3. Read [SIX-GLOBAL.md](SIX-GLOBAL.md). A long list forces a unique disjoint triple. Once long lists are excluded, degree counting forces at least three splits at each pair and at least five disjoint partners for each triple. The graph of disjoint triples is then connected. This proves Proposition 21 and also explains how the six original cases fail.

## 2. Section 10 with a direct graph check

Here the starting object is any nonempty triple family on at most thirteen points with no weak reduction. Use the [cover and tree bounds](paper.tex#L1712-L1745). The [appendix of the profile proof](PROJECTION-PROFILES.md#appendix-checking-the-small-induced-graphs) lists the certificates needed for each forbidden marking and explains how the graph search covers them. The program needs only GCC or Clang with a C++17 standard library. Run the following in Bash from the repository root.

```bash
set -euo pipefail
out=$(mktemp -d)
cxx=("${CXX:-c++}" -std=c++17 -O3 -Wall -Wextra)
if [[ $(uname -s) == Darwin ]]; then
    cxx+=(-isystem "$(xcrun --show-sdk-path)/usr/include/c++/v1")
fi
"${cxx[@]}" -DAUDIT checks/projection-direct.cpp -o "$out/projection-direct"
"$out/projection-direct"
```

The program checks each count by order and prints `PASS` on success. The fast mode checks every directly obtained certificate and reuses it on eligible subgraphs. To check every surviving completion directly, continue in the same shell.

```bash
"${cxx[@]}" -DFULL -DAUDIT checks/projection-direct.cpp -o "$out/projection-full"
"$out/projection-full"
```

| Mode | Marked patterns | Direct tests | Two matchings | Reductions |
|---|---:|---:|---:|---:|
| `AUDIT` | 1,173,719 | 5,672,782 | 5,671,556 | 1,226 |
| `FULL` and `AUDIT` | 1,173,719 | 70,114,879 | 70,089,556 | 25,323 |

The fast run checks for inheritance before testing minimum degree. Its `inherited` column includes some graphs the full run discards for low degree. Compare the direct counts for the selected mode. A count mismatch, an unresolved graph or a failed witness check exits unsuccessfully.

With the graph restrictions established, follow [the profile proof](PROJECTION-PROFILES.md) through its degree table. Finish with the [construction of twelve packed triples](paper.tex#L1815-L1845). This contradicts the only surviving packing number, eleven.

## 3. Comparing with the original checks

The following comparisons are optional for the two substitutions. Run them in the same shell. They require Python 3.10 or later and Node.js 18 or later. Compare the original five-list check, local search and enumeration of triple systems. The final two commands audit translation of all 22 original formulas without invoking a SAT solver.

```bash
python3 -IBS checks/check_five_lists.py
"${cxx[@]}" checks/six-local.cpp -o "$out/six-local"
"$out/six-local"
node checks/projection-triples.js
python3 -B checks/translation.py > "$out/translation.txt"
diff -u logs/translation.txt "$out/translation.txt"
```

The [five-list note](FIVE-LISTS.md) gives the cut counts. The local search reports one exceptional instance, outside the marked case. The triple enumeration returns the same three profiles. The [translation log](logs/translation.txt) covers 2,836,777 clauses and 120 negative controls. Translation checks the assignment of clauses given the mathematical premises. The SAT refutations are checked separately.

For the full original suite, use the [build requirements](README.md#original-article-and-checks), including nauty and CaDiCaL. The [original reproduction notes](checks/fourteen.md) give the commands for retaining individual certificates.

```bash
python3 -B verify.py graphs
python3 -B verify.py six
python3 -B verify.py H
python3 -B verify.py M
```

The `six` command replays the six Section 9 branches. The `H` and `M` commands replay six and ten Section 11 branches. The [workflow](.github/workflows/check.yml) retains these original jobs and runs the fast direct graph check as an extra step of the graphs job, with a five-minute step limit. Locally, run the direct check in Section 2 of this guide separately from `verify.py`.
