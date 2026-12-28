# Deleting a maximum packing on eleven points

**[Theorem 5](paper.tex#L261-L269).** Let $T$ be a finite family of distinct triples on at most eleven points. A packing shares no pair between its members. Write $p=\nu(T)$ for the maximum packing size and $\tau$ for the least number of pairs covering a family by inclusion. Then
$$
 \exists P\subseteq T\quad P\text{ a packing},\quad |P|=p,\qquad
 \tau(T\setminus P)\le 2p .
$$
Here we delete only the packed triples. We prove the statement separately from the four-set argument. The substantial computation within this argument is a graph lemma on ten vertices. The only earlier inputs are these two bounds, needed just on subsystems of the same eleven points.

* **N9** ([Lopez, Theorem 1](https://github.com/Javilop/erdos-719-link-covers/blob/6929656f4423321bcf5b69bb7e81b2a28060f6a1/nine.tex#L61-L71)). For $q=\nu(R)\le9$, one has $\tau(R)\le2q$.
* **D10** ([Lopez, Theorem 1](https://github.com/Javilop/erdos-719-twenty-one/blob/d1c9acaa57a057d07856ca05bff1587b2617641f/paper.tex#L59-L66)). For $q=\nu(R)\le10$ some maximum packing $Q$ satisfies $\tau(R\setminus Q)\le2q$. We only need the case $q=10$.

## 1. What failure implies

Assume **every** maximum packing leaves cover number at least $2p+1$. The whole family costs at least that much as well. A split into parts of sizes 6 and 5 gives a cover by the 25 pairs inside the parts. On at most ten points a split into parts of size at most five costs at most 20. By D10 we have eleven points and $p=11$ or $12$.

Say two triples touch if they share a pair. For a packing $H$ of $h$ triples let $R$ be the family left after removing $H$ **and all its contacts**. Then $\nu(R)\le p-h$, with equality exactly when $H$ extends to a maximum packing. The removed triples cost at most $3h$, using all pairs of $H$.

**Every packing of size one or two extends.** Otherwise $\nu(R)\le p-h-1$. When this bound is at most nine, N9 gives a cover of $T$ of cost at most $3h+2(p-h-1)\le2p$. For $p=12,h=1$ the remainder has packing number at most ten. If nonempty, pay the three pairs of any one triple and use N9 off its contacts. This costs at most $3+18=21$ for $R$, hence 24 overall. This proves [the extension step](paper.tex#L278-L296).

## 2. Excluding $p=12$ by two averages

Write $\lambda(e)$ for the number of triples through a pair $e$. If $1\le\lambda(e)\le5$, put one of them into a maximum packing $P$. The ends of $e$ and the at most four remaining completions fit on the six-side. Each surviving triple through $e$ then has all three points on that side. Omit $e$ from the split cover, for a cost of 24. If $\lambda(e)=0$ place just its ends there and use any $P$. Both contradict failure.

Thus $\lambda(e)\ge6$ for every pair. For $m=|T|$ we have $3m\ge55\cdot6$, so $m\ge110$. On the symbols $0,\ldots,9,a$ take the following 17 triples.
~~~text
012 034 056 078 09a 135 146 179 18a 237 248 25a 269 368 457 589 67a
~~~
They share no pair. A uniform relabelling hits $T$ on average $17m/165$ times, at most 12. Thus $m\le116$.

Take $x$ lying in at most $3m/11$ triples. Its link $G$ on the other ten points has edges $uv$ when $xuv\in T$, hence minimum degree at least six. It has two edge-disjoint perfect matchings. Indeed on ten vertices minimum degree five suffices for one. Otherwise two unmatched vertices of a maximum matching send at least ten edges into at most four matched pairs. Three edges to one pair give an augmentation. Delete a first perfect matching and apply this again.

Since $\sum_e(\lambda(e)-6)=3(m-110)$ with nonnegative terms, one of the two matchings $M$ satisfies
$$
 \sum_{e\in M}(\lambda(e)-1)\le25+\tfrac32(m-110).
$$
Discard the triples through $x$ and all triples using an edge of $M$. The subtraction of one per edge accounts for the triple already discarded through $x$. At least
$$
 \tfrac8{11}m-25-\tfrac32(m-110)\ \ge\ 554/11
$$
triples remain, say $R$. Name the pairs of $M$ as $01,23,45,67,89$. The group preserving $M$ is transitive on the $\binom53 2^3=80$ allowed triples. Here is a packing of twelve of them.
~~~text
024 035 068 079 126 137 149 158 257 346 478 569
~~~
A uniform image hits $R$ on average $12|R|/80>7$ times. Take eight hits and add the five triples through $x$ from $M$. No pair repeats. This contradicts $p=12$. See [the two packings and averages](paper.tex#L298-L347).

## 3. Restrictions on a link when $p=11$

Three absent pairs would fit on the six-side and save three, giving a cover of cost 22. Hence at least seven points are **full**, meaning each forms a used pair with every other point. Fix such a point $x$, with link $G$. In a graph $G-J$ deletes just the edges of a matching $J$. Write $c$ for minimum vertex-cover size. A *cut* here is a three-set with at most two neighbours outside it.

**Payment rule.** A matching $J$ of size $h$ lifts to the $h$ packed triples $xuv$ for $uv\in J$. Pay the $h$ pairs in $J$ and the pairs $xw$ for vertices $w$ covering the other link edges incident to the ends of $J$. This covers the lifted triples and all contacts. A contact away from $x$ must contain $uv$, and one through $x$ must use a link edge at an end of $uv$.

We derive [the three tests of Lemma 6](paper.tex#L349-L423).

1. **Degrees and pairs.** No nonempty $J$ can use at most $h$ extra payments in the rule. The remainder has packing number $q\le11-h$. For $q\le9$ use N9, giving at most $2h+2q\le22$. For $q=10$ we have $h=1$. The packing supplied by D10 together with the lift is maximum in $T$, and its deletion leaves a cover costing at most $2+20$. Both cases are impossible.

   Fullness excludes isolates. A leaf allows its incident edge as $J$, paying its neighbour. For adjacent vertices with at most one external neighbour take their edge and pay that neighbour if present. Thus minimum degree is at least two and an adjacent pair has at least two external neighbours. Nonadjacent vertices with at most two neighbours in total must share the same two. Match them to those neighbours and pay both neighbours. This also violates the rule, so a nonedge has at least three external neighbours.

2. **Short matchings.** Whenever the lift of $J$ extends to a maximum packing $P$, a cut $Y$ in $G-J$ is impossible. Put $x,Y$ and all the external neighbours of $Y$ on the six-side. Omit all three pairs $xy$ with $y\in Y$. Any surviving triple $xyz$ needing one has its opposite pair $yz$ still paid. This saves three, even if $P$ removes further edges through $x$. In particular $G-J$ has no cut for $|J|\le2$, including the empty matching.

   If two nonadjacent degree-two vertices $u,v$ occur, match them to distinct neighbours and extend. The points $x,u,v$ and the remaining neighbours of $u,v$ occupy at most five places. A missing pair could be placed on one side by filling in its other end if necessary, or by keeping both ends out if neither is placed. Omit $xu,xv$ and this missing pair. The opposite pair of each surviving triple is still paid since it cannot be missing. Hence **all eleven points are full** in this case.

3. **Two successive matchings.** Take any inclusion-maximal matching $J$ with $h\ge3$ and $c(G-J)\le h+2$. If the lift failed to extend, the rule and N9 would cost at most $h+(h+2)+2(11-h-1)=22$. In an extension $P$ there is no further triple through $x$, by maximality of $J$. Thus the link in $T\setminus P$ is exactly $G-J$, and has no cut. If it contained a matching $K$ of size $j\ge2$ with $c((G-J)-K)\le j$, apply the rule **in** $T\setminus P$. The cost there is at most $2j$ plus N9 on a remainder of packing number at most $11-j\le9$. This again gives 22. Hence no such $K$ exists.

## 4. One finite graph lemma and the contradiction

For each edge $yz$ of $G$ take the induced graph $D$ on the other eight vertices. A factor means a perfect matching of the **complete** graph on those eight vertices. Define

* $A$ if $D$ contains a factor,
* $B$ if deleting any one factor from $D$ always leaves a factor,
* $C$ if deleting any two edge-disjoint factors always leaves a matching of size three.

The deleted factors can include edges absent from $D$. Assign $w_G(yz)$ by the first applicable row.

| Condition | Weight |
|---|---:|
| $C$ fails | $4$ |
| $A$ fails | $1$ |
| $B$ fails | $0$ |
| Otherwise | $-2$ |

**[Finite Lemma 7](paper.tex#L425-L458).** Assume the degree and pair tests of part 1, the no-cut test for all $|J|\le2$ of part 2, and both prohibitions in part 3. Put $b=10$ if two nonadjacent degree-two vertices occur, $b=6$ otherwise. Then every $U$ of size at least $b$ satisfies
$$
 \sum_{yz\in E(G[U])}w_G(yz)<0 .
$$
The finite verification is specified below. In fact checking just size $b$ suffices. Summing over the $b$-subsets of $U$ counts each edge $\binom{|U|-2}{b-2}$ times, always with its weight in the original graph.

At each full $x$ take $U$ to be the **other full points**. There are at least six, or all ten in the exceptional case. Sum the inequalities over full $x$. Each triple of full points contributes its three weights, and these are all contributions. Some $xyz$ has negative total weight.

Its three graphs $D$ are on the same eight points. All have $C$ since $4-2-2=0$. At least two have $A$ since $1+1-2=0$, and one has $B$ since a negative term is necessary. Reserve a graph with $B$ for the second choice. In another with $A$ take a factor. In the reserved graph take a factor avoiding those edges. In the last graph use $C$ to take three disjoint edges avoiding both factors. Lift through the respective points $x,y,z$. Within a lift the ends are disjoint, between lifts no outside pair repeats, and each lift meets $xyz$ in one point. This gives [a packing of size $4+4+3+1=12$](paper.tex#L460-L477), the final contradiction.

## 5. Replaying only the graph lemma

The [commands](checks/eleven.md) need nauty 2.9.3, a C++17 compiler and Python 3. The [recorded outputs](logs/graphs.txt#L57-L64) and [driver](verify.py#L86-L101) isolate the checks. No SAT instance from the later sections enters here.

* [Basic tests](checks/eleven.cpp#L193-L207) and [cuts](checks/eleven.cpp#L22-L43). For a three-set $Y$, only an outside vertex with just one edge to $Y$ can disappear under matching deletion. The maximum number of disappearances with at most $k$ deletions equals the smaller of $k$ and the number of vertices of $Y$ having such a private neighbour. The chosen edges are disjoint because each outside endpoint has just one edge to $Y$.
* [Successive matchings](checks/eleven.cpp#L44-L86). Skipped vertices in the first search must remain independent, exactly the maximality condition at a leaf. The second search has no such constraint and starts with all ten vertices available again. The tests $c\le h+2$ and $c\le j$ are searches for independent sets of sizes $8-h$ and $10-j$.
* [Weights](checks/eleven.cpp#L105-L192). There are $7\cdot5\cdot3=105$ factors. Every three-edge matching extends to a factor in the complete graph. The [literal comparison](checks/eleven_weights.cpp#L12-L102) checks the weights on all 12,346 unlabelled graphs on eight vertices without the shortcut in `third`. Two factors with no common edge have union an eight-cycle or two four-cycles, and both shapes split by alternation. This gives $7!/2+\binom84\cdot 3^2/2=2{,}835$ deletion sets.
* [Subset sums and control flow](checks/eleven.cpp#L208-L264). The executable checks all required sizes, adding back one vertex at a time. It can stop at either a violation of the successive-matching test or strict negativity. Neither test is required to fail when the other succeeds.

| Ten-vertex graphs up to relabelling | Count |
|---|---:|
| Read from `geng` | 12,005,168 |
| Pass basic tests | 5,671,573 |
| Discharged by a forbidden configuration of part 3 | 5,412,683 |
| Discharged by negative weights | 258,890 |

The last two counts partition the survivors in the program's test order. The [count check](checks/eleven_counts.py#L17-L68) compares the input totals by edge count with Burnside's formula and checks both displayed packings. Enumeration up to isomorphism uses `geng`. Agreement of counts alone would not rule out a repeated graph replacing an omitted one.

**A short check on the shortcut in [`third`](checks/eleven.cpp#L152-L183).** Suppose the two deletions leave a graph $H$ with matching number at most two. We show that removing $r=0,1$ or $2$ vertices must leave at least $2,4$ or $6$ isolates respectively. If the matching number is at most one, the nonisolated part is empty, a star or a triangle, giving this immediately.

Otherwise take a maximum matching $ab,cd$. The four free vertices are independent. Unless there are two isolates, at least three free vertices have neighbours. Some matched pair, say $ab$, has at least two distinct free neighbours between its ends. Only one end, say $a$, sees any of them, since otherwise the matching augments. A two-edge matching in $H-a$ would have to use every free neighbour of $a$ to prevent augmentation. Thus it uses two of them, matched to $c,d$ since $b$ sees none, and we could add $ab$. Hence $H-a$ has matching number at most one. A triangle leaves four isolates there, and for a star we can also remove its centre, leaving six. Each isolate had degree at most two outside the removed vertices before the two factor deletions. This is the necessary condition used to skip impossible failures of $C$.

## 6. Exactly what this gives for four-sets

In the [minimal family of §2](paper.tex#L161-L185), a point link $T_x$ has no weak reduction. Indeed a packing of $p>0$ triples with its outside contacts covered by $2p$ pairs lifts through $x$. Pay the $p$ opposite triples and those pairs extended by $x$. This covers the packed four-sets and all their contacts in at most $3p$ faces, contradicting minimality. An active point has a nonempty link. If it had at most eleven active neighbours, Theorem 5 would give precisely such a reduction.

Thus [each active point has at least twelve neighbours](paper.tex#L1070-L1076), so $n\ge13$. At $n=14$ the inactive pairs form a matching. The [separate appeal to shadow defects](paper.tex#L1386-L1390) (55t8hy) is needed only for $n=13$ in [the final chain](paper.tex#L2120-L2128). It plays no role in Theorem 5.

This note follows Javi Lopez's §3, with assistance from OpenAI Codex. The two earlier bounds and the finite graph verification are explicit dependencies. The [Lean scope](paper.tex#L2175-L2188) is limited to different steps.
