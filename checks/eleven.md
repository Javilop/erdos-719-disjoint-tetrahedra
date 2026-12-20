# Eleven-point theorem

Run from the directory containing these sources. The commands use Bash, a C++17 compiler (Clang or GCC), Python 3 and the graph generator `geng` from nauty 2.9.3. Put the executable on PATH or set `GENG` to its full path. Keep C++ and Python assertions enabled.

```bash
set -euo pipefail
generator="${GENG:-geng}"
c++ -O3 -std=c++17 -Wall -Wextra -Werror eleven.cpp -o eleven
c++ -O3 -std=c++17 -Wall -Wextra -Werror eleven_weights.cpp -o eleven_weights
"$generator" -q 8 | ./eleven_weights
"$generator" -q 10 | ./eleven > eleven.log
python3 -B eleven_counts.py eleven.log
```

The first stream checks all 12,346 unlabelled graphs of order eight against a second implementation of the deletion tests. The main stream uses every unlabelled graph of order ten. The five columns in its log give the edge count, number of graphs read, number passing the basic tests, number rejected by the two-matching test and number discharged by negative weight sums. Use `eleven_counts.py` even if `eleven` exits successfully. It checks the input totals for each edge count by Burnside's lemma, the totals below, and both explicit triple packings. A truncated enumeration fails the count check.

```text
weights verified for 12346 graphs, 105 factors, 2835 deletion unions
graph counts by edge verified via Burnside
graphs, basic survivors, two phases, weights: 12005168 5671573 5412683 258890
packing on 11, size 17, verified
packing on 10, size 12, verified
```
