# The three surviving degree profiles in Section 10

This gives a written proof of the [three degree profiles](paper.tex#L1784-L1813) used in Lemma 22 at revision `d7d26323`. It assumes the [small induced graph restrictions](paper.tex#L1746-L1759). The appendix gives a separate finite check of those restrictions from marked graphs using [projection-direct.cpp](checks/projection-direct.cpp). The [reproduction guide](SECTIONS-9-10.md) explains how to check the lemma using either route.

## Setup

As in [Section 10](paper.tex#L1704-L1745), let $T$ be a nonempty family of triples on at most thirteen points with no weak reduction. Pad to thirteen points. Delete four points $A$, write $W$ for the remaining nine and suppose the family $R$ of surviving triples has size $f\le6$. No point meets all of $R$, since adding it to $A$ would cover $T$ with five points. In particular $f\ge1$.

Write $j_v$ for degrees in $R$. The simple graph $D$ on $W$ consists of the pairs in triples of $T$, including pairs whose only extensions lie in $A$. It contains every pair covered by $R$. Let $e$ and $d_v$ denote its size and degrees, and write $m\ge n$ for its largest two degrees. We use the small induced graph restrictions throughout. With $p=\nu(T)\ge11$ and $x_+=\max(x,0)$, the bounds of Section 10 give

$$
 \sum j_v=3f\le18,\qquad j_v\le5,\qquad d_v\le 3+j_v,
$$
$$
 s=\sum d_v=2e\ge4p-10+2(m-4)_++2(n-6)_+.
$$

Call a point high if $j_v\ge3$, and let $t$ count these points. Thus $t\le6$. Any four points have total $R$-degree at most 16. Indeed at most four triples lie entirely on the given points and every other triple meets them at most twice, giving at most $2f+4$ incidences.

## The packing number and the number of high points

Always $s\le45$, so $p\le13$. For $p=13$, the lower bound forces $m\le5$, but at most six points can have $d_v=5$ since $j_v\le2$ implies $d_v\le4$. Hence $s\le42$, whereas $m=5$ requires $s\ge44$ and $m\le4$ gives $s\le36$.

For $p\le12$ all points outside the high set have $d_v\le3$. The high points with $j_v=3,4,5$ have $d_v$ at most $5,7,8$, respectively. Degree six in $D$ requires $j_v=5$.

Suppose $p=12$. If $m\le4$ then $s\le36<38$. For $m=5$ we have $s\le27+2t\le39<40$. If $m\ge6$ and $t\le4$, the high points contribute at most 16 above the baseline of three per point, using $d_v-3\le j_v$ and the four-point bound. For $t=5$ they also contribute at most 16, since each point starts with an allowance of two at $j_v=3$ and there are at most three additional incidences, each adding at most two. For $t=6$ all six have $j_v=3$. Thus $s\le43$, ruling out $m\ge7$. For $m=6$, each additional incidence above three adds at most one to the allowance of two, so $s\le27+2t+(18-3t)=45-t$ for $t\ge4$, below 42. For $t\le3$ we have $s\le36$. This leaves $p=11$.

Now suppose $t\le4$. Only the four largest degrees of $D$ can exceed three. Their sum is at most the sum of the others plus 12, by counting internal edges twice. Hence $s\le42$. We have $m\ge4$. For $n\le5$ the bounds
$$
 26+2m\le s\le m+3n+15
$$
would force $m\le3n-11<n$. For $n=6$ the second through fourth degrees must sum to at least $m+11\ge17$, so together with the first they include two sixes, a degree at least six and a degree at least five. Their $R$-degrees sum to at least $5+5+4+3=17$, impossible. For $n\ge7$ the lower bound forces $s=42$ and $m=n=7$. The four largest degrees sum to 27, hence are $7,7,7,6$. This again requires 17 incidences. Thus $t=5$ or $6$.

## The triples are forced

The [small induced graph restrictions](paper.tex#L1746-L1759) imply that any two triples through a point of $R$-degree two or three share a second point. For degree three its three incident pairs form a star or triangle.

In this section degrees refer to $R$. No two points of degree three occur together three times. Otherwise write those triples $uvx_1,uvx_2,uvx_3$. The remaining at most three triples avoid $u,v$. A high point among the $x_i$ cannot have degree three, since each additional triple through $x_i$ would then have to contain $u$ or $v$. It must therefore be in at least three remaining triples. Every other high point apart from $u,v$ also needs three remaining triples. At least three high points must therefore be in all three remaining triples, contradicting distinctness.

Suppose some $w$ has degree five. There must be six triples, with a unique triple $B$ avoiding $w$. The other points have total degree 13. At least four are high, so at most one incidence is outside the high set and at most one of the four other high points exceeds degree three. The two possibilities cannot occur together, as four high points already use twelve of the thirteen incidences. Thus at least two points of $B$ have degree three. For each such point $x$, the two triples through $w,x$ must use the other two members of $B$ as their third points, by the shared-second-point property. Thus three of the five triples through $w$ use pairs of $B$. A high point outside $B\cup\{w\}$ has at most two available triples, a contradiction.

All high degrees are now three or four. Two points of degree three cannot occur together exactly once. If their unique common triple is $uvw$, every other triple through either $u$ or $v$ also contains $w$, forcing degree at least five.

Let $U$ be the set of points of degree three in $R$. There are at most three points of positive degree outside $U$. Indeed the high points consume at least $3t$ incidences, and each point of degree four or of positive degree below three consumes at least one of the remaining $18-3t\le3$.

The three pairs at any $x\in U$ cannot be a star. Its centre would occur with $x$ three times, while each leaf would occur with $x$ once. Hence all four would have positive degree outside $U$, which is impossible. Thus the pairs form a triangle. No two members of $U$ can occur together. Otherwise they share two triples, and their triangles force all four triples on the same four points. A fifth high point could occur at most twice.

Consequently $3|U|\le f\le6$. Since there are at least five high points, their total degree is at least $4t-2\ge18$. Equality holds throughout. The degrees are $4,4,4,3,3,0,0,0,0$. Writing $U=\{u,w\}$ and $C$ for the three points of degree four, the six triples use one of $u,w$ and two points of $C$, in all possible ways.

## The degree table

Write $Z$ for the four points outside $U\cup C$. The degrees in $D$ are at most five on $U$, are in $\{4,5,7\}$ on $C$, and are in $\{0,1,3\}$ on $Z$. Let $k$ count the sevens. Then $s\le37+2k$.

For $k=1$ the lower bound is 40, and for $k=2,3$ it is 42. Thus positive $k$ requires $k=3$ and $s=42$ by parity. For $k=0$ we must have $m=5$ since otherwise $s\le32$, so $s=36$. In each case exactly one unit is lost from the upper bound. This loss cannot come from $Z$, so all four of its degrees are three.

| Degrees on $U$ | Degrees on $C$ | $e$ |
|---|---|---|
| 4,5 | 5,5,5 | 18 |
| 4,5 | 7,7,7 | 21 |
| 5,5 | 4,5,5 | 18 |

These are precisely the inputs to [the final packing construction](paper.tex#L1815-L1845). Apply that construction with the four deleted points $A$ as colours. It gives twelve triples in a packing, contradicting $p=11$. This finishes the application to Lemma 22 without the enumeration of unlabelled triple systems.

## Appendix. Checking the small induced graphs

The separate C++17 program [projection-direct.cpp](checks/projection-direct.cpp) starts with the induced graph on marked points. It needs GCC or Clang and the standard library, with no external data, graph generator or solver. The [reproduction guide](SECTIONS-9-10.md) gives commands for both modes.

Let $d$ denote the number of marked vertices in a point link, $k\le4$ the number of unmarked vertices on its support, and $j$ the number of edges induced by the marked vertices. In this appendix $n=d+k$ is the support size. A nonempty support has at least five vertices. For $d=0$ the conclusions are immediate. For $j\le3$ we need $d\le j+3$ by the tree bound. For $j=4$ the only restriction to check is at $d=6$. The following table specifies every target for [test (7)](paper.tex#L1526-L1551). In any row a valid link reduction also certifies exclusion. The row labelled “Reduction only” requires such a reduction.

| $j$ | Patterns to exclude | Required certificate |
|---|---|---|
| 0 | $d=2$, or a marked point misses a member of the four deleted points | $\ell=2$ |
| 1 | $d=4$ | Reduction only |
| 2 | $d=4,5$ | $\ell=d-1$ |
| 3 | $d\le5$ and two marked edges are disjoint | $\ell=2$ |
| 3 or 4 | $d=6$ | $\ell=3$ |

In the first line a missing support vertex counts as a missed neighbour. With two marked edges on at most three points the graph is a path. Three pairwise intersecting edges form a star or triangle. The targets therefore give exactly the cited restrictions, since $\ell=2,3,4$ excludes $p\le11,12,13$ respectively.

The program tries each simple graph on the $d$ marked vertices and retains the least edge mask under all permutations. It represents the cross edges by the $k$ neighbourhoods in the marked set, in sorted order. Any permutation preserving the marked graph and lowering this tuple after sorting discards a duplicate. The remaining possibilities include every marking up to relabelling. The only preliminary filters are [Lemma 3](paper.tex#L213-L243) on independent marked sets and the minimum degree bounds.

For each pattern, consider every graph on the unmarked vertices. A first matching is built by either pairing the first undecided vertex or leaving it unmatched, with the unmatched set kept independent. The first cover is tested by its independent complement. For a second matching of size $j'$ choose the $n-j'$ points outside its cover. Every remaining edge between them must belong to this matching. Check that the forced edges are disjoint, then extend them by ordinary matching recursion. The reduction test uses isolated edges outside the proposed payment and matches further edges on the payment set and the isolated outside vertices, as justified in [Section 9](paper.tex#L1552-L1560).

The default run reuses witnesses. Deleting any subset of the unmarked edges while keeping all matching edges preserves maximality of the first matching, both covers and any payment. Reuse requires both containment in the previously tested graph and retention of every required edge. The `FULL` build disables reuse. With `AUDIT` the program inspects every directly found certificate. In particular, it checks both proposed covers edge by edge and verifies maximality by checking that the endpoints of the first matching meet every original edge.

Counts refer to marked patterns, so they differ from counts of unlabelled graphs in the paper. The default counts below record direct tests after filtering. Every test succeeded by one of the two indicated certificates. The program compares all five counters by order against fixed reference values after completing the search.

| Order | Patterns before completion | Direct tests | Two matchings | Reductions |
|---|---:|---:|---:|---:|
| 5 | 3 | 2 | 2 | 0 |
| 6 | 65 | 3 | 3 | 0 |
| 7 | 469 | 1,213 | 1,212 | 1 |
| 8 | 6,618 | 45,051 | 43,856 | 1,195 |
| 9 | 51,502 | 167,166 | 167,144 | 22 |
| 10 | 1,115,062 | 5,459,347 | 5,459,339 | 8 |

The default run performs 5,672,782 direct tests. Its additional `inherited` counter counts 67,045,723 completions handled by reuse **before** the minimum degree filter. That figure includes completions which the full run discards for low degree.

With both `FULL` and `AUDIT` enabled, the same 1,173,719 patterns give 70,114,879 direct tests after the degree filters. Of these, 70,089,556 use the two-matchings test and 25,323 use a reduction. No pattern remains unresolved.
