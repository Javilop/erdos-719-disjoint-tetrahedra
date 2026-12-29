# The local bounds used in Section 9

This note proves the local bounds needed for the [six formulas of Section 9](paper.tex#L1512-L1702) at revision `d7d26323`. Together with [the global argument](SIX-GLOBAL.md), it gives a proof of Proposition 21 without the local searches or the six SAT refutations. We use the paper's pair-link lemmas and successive-matchings test, including their earlier inputs. See the [reproduction guide](SECTIONS-9-10.md) for the scope of each check.

## Scope

Work under the [standing assumptions of Section 9](paper.tex#L1514-L1524), in particular irreducibility and the absence of three pairwise vertex-disjoint members. Suppose a [six-point transversal](paper.tex#L1567-L1582) exists. Its points are colours and the other eight points are exterior. The list of an active exterior triple consists of the colours extending it to a member of the family. By the minimum degree bound for pair links, every list has size at least two. We initially allow all sizes from two through six.

Let $e$ be an active exterior pair and $G$ its link on its support. Write $U$ for the $d=d_e$ independent exterior vertices of $G$, $C$ for its $b\le6$ active colours, and $J=G[C]$. Call members of $U$ rows in this note. The list at a row $z$ is the list of $ez$, namely its neighbourhood in $G$. A two-list is a list of size two, and a three-list has size three.

**For the following three local bounds only**, assume every list at $e$ has size two or three. For either end $v$ of $e$ we prove the following.

1. If $d=4,5$, or if $d\ge2$ and $J$ has a vertex cover of size at most two, then $p_v\ge10+d$.
2. If $d=5$, at most three lists have size two.
3. If all edges of $J$ lie in a triangle, then $d\ge2$ and all lists have size three.

These suffice for [the degree and list clauses](checks/six-lists.py#L68-L89). A pair is marked if it is active and its six remaining exterior points split into two active triples. The thresholds for $d=2,3$ are imposed only for marks. For $d=4,5$ they also apply without a mark when all lists are short. Use [the point-cover bound](paper.tex#L1567-L1577) $D_v\ge2p_v-14$ to obtain $D_v\ge6+2d$. The [local assertion](paper.tex#L1592-L1603) for unmarked pairs of degree two or three without a two-point cover is outside our scope.

## Tools

By [the pair-link facts](paper.tex#L201-L243) every nonempty independent set has more neighbours than members (strict Hall). If its complement has just one more member, every point of the complement sees at least two of its members. The minimum degree is at least two and the order at least five. Also $d<b$ and [there are at least two colour edges](paper.tex#L1577-L1590).

A nonempty matching $F$ gives a reduction if a set of at most $|F|$ vertices covers every other edge touching an endpoint of $F$. We say those vertices pay for $F$. This contradicts irreducibility. Deleting a matching deletes its edges only.

**The split argument starts with no upper bound on list sizes.** Suppose [a marked pair](paper.tex#L1637-L1662) $e$ leaves split triples $t,u$ with lists $A,B$. No edge $f$ of $J$ allows distinct representatives of $A\setminus f,B\setminus f$, since they would give three disjoint members of the family together with $ef$. If $|A|\ge4$ this forces $B=f$ for every $f$, impossible.

If $|A|=3$, any edge $f$ not contained in $A$ leaves at least two choices in $A$ and hence forces $B=f$. As there are at least two distinct edges, one edge lies in $A$. For this edge $B\setminus f\subseteq A\setminus f$, so $B\subseteq A$. It follows that every edge lies in $A$. The same argument applies with the triples exchanged. In particular two three-lists in a split agree.

For two lists of size two, equal lists meet every edge. If they intersect in one colour all edges lie in their union, and if disjoint the only possible edges are the lists themselves. In all cases $J$ has a two-point cover. Therefore $d\ge1$ by strict Hall and minimum order, and the complete six-colour exception cannot occur.

All lists at $e$ are short. Indeed for any active $ez$ with $z\in t$, apply the same split argument to the triples $ez,u$. Their complementary pair $t\setminus\{z\}$ is active because $t$ is active. The case $z\in u$ is symmetric. Thus the local bounds apply at $e$. If $|A|=3$, the colour edges lie in its triangle and assertion 3 gives the additional restrictions.

For assertion 1, assume $d\ge2$. We use [test (7)](paper.tex#L1526-L1551). We give edge-disjoint matchings $M,N$ of sizes $h,j\ge d$, with $M$ maximal. We need covers of sizes at most $h+2$ after $M$ and $j$ after both matchings. The first cover will be $C$. A colour is clean if no row incidence remains there after both matchings. For the second cover one may omit any set of clean colours with no remaining edges among them.

A transversal matches every row to a distinct listed colour. Two edge-disjoint transversals exist exactly when
$$
 \sum_c\min(2,d_S(c))\ge2|S|\qquad(S\subseteq U),
$$
where $d_S(c)$ counts edges from $S$ to $c$. Give capacity two to the source-to-row and colour-to-sink arcs and one to each incidence. Minimizing a cut over the colour side gives the displayed inequalities. Alternate the integral selection along paths and even cycles. This also works with parallel incidences.

## One or two extra colours

**$b=d+1$.** Every colour occurs at least twice by the pair-link facts on $U$. Hence there are at most $3d-2b=d-2$ two-lists, proving assertion 2. Sets of at most two rows pass the cut test without truncation. For $|S|\ge3$ the sum is at least $2b-3(d-|S|)\ge2|S|$, since $d\le5$. Take the two transversals. Only one colour is unmatched by the first. At most $d$ incidences remain after both, so a clean colour can be omitted. This includes [the five-list case](FIVE-LISTS.md).

**$b=d+2$.** Every colour occurs, since otherwise $U$ together with an absent colour violates strict Hall. Here $d\le4$. A failing set of three rows sees at least four colours. Two colours common to all three rows would already give a truncated sum of at least six. Thus failure requires just one common colour and six incidences, giving lists $z1,z2,z3$ on four distinct colours. These cannot be all the rows, since for $d=3$ there would be five colours.

A failure at four rows means the six colours contribute at most seven. Five occur once and the sixth three or four times. In the first case all four lists are pairs. In the second, three are pairs and one is a triple. Again there are three two-lists of the stated form. In either failure $d=4$ and the remaining row $y$ contains the two other colours $a,b'$.

If $a$ sees one of $z,1,2,3$, use that edge, match $y$ to $b'$ and match the three rows into the remaining three colours by strict Hall. All colours except $b'$ pay for this matching of size five. The same applies with $a,b'$ reversed. Otherwise minimum degree forces the edge $ab'$, paid by $y$. This excludes failure.

Choose two edge-disjoint transversals $P,Q$ with $P$ using every colour of multiplicity at least three. There are at most three such colours since $b+2r\le3d$ for their number $r$. If $r\le2$, start with any pair. To insert a missing such colour in $P$, among its rows avoid the one possibly using it in $Q$ and the one possibly using another such colour in $P$. Switch at a remaining row. If $r=3$, equality forces $d=4$, all rows of size three and the three multiplicities equal to three. Start with $P$ alone by Hall and switch as above, avoiding at most two rows. After deleting $P$ each row has two incidences and each colour at most two, giving $Q$ by Hall.

Let $a,b'$ be the colours omitted by $P$. If $Q$ omits the same pair, switch a row containing $a$ to $a$ in $Q$. This preserves disjointness since $P$ avoids $a$.

* If $ab'$ is an edge, take $N=P+ab'$ and $M=Q$, adding the edge on the pair missed by $Q$ if present. This makes $M$ maximal. At least one colour is clean, giving a cover of size $d+1$.
* Otherwise insert every missing incidence of $a,b'$ into the union of the transversals, each time dropping a selected incidence in that row outside the pair. Both colour capacities hold by their multiplicities. Alternate again. Use one transversal as $M$, adding its omitted edge if present, and the other as $N$. The clean nonadjacent pair $a,b'$ can be omitted.

## At least three extra colours and a two-point cover

Assume $d\ge2$ and $b\ge d+3$, and let $a,b'$ cover $J$. Then $L=C\setminus\{a,b'\}$ is independent, so $b-2<d+2$. Thus $b=d+3$, $d=2,3$ and $|L|=d+1$. Every row and both cover colours see at least two members of $L$. At least one row sees a cover colour, since otherwise the independent set $U\cup\{a\}$ would force $b'$ to have two neighbours there.

Between $U\cup\{a,b'\}$ and $L$ merge $a,b'$ into one row $z$, retaining parallel edges. Seek two edge-disjoint perfect matchings. Lifted back, each has size $d+1$ and leaves one vertex unmatched, so the first is maximal and its cover has size $d+3$. At most $(3d-1)-2d=d-1$ incidences from $U$ to $L$ remain, so two clean colours in $L$ can be omitted.

Sets of at most two ordinary rows pass without truncation. For the singleton $\{z\}$ the truncated sum is at least four, since $z$ alone has at least four incidences and multiplicity at most two at each colour. Monotonicity then deals with any set of at most two rows containing $z$. The whole set passes by minimum degree. For $d=3$ a set of three rows containing $z$ has at least eight incidences. Each of the four columns retains at least one incidence by minimum degree, and has at most four. A truncated sum of at most five would allow at most $1+1+1+4=7$ incidences.

The remaining cut is $S=U$ for $d=3$. If some $c\in L$ has no row incidence, use the independent set $U\cup\{c\}$. Every other member of $L$ has at least two row incidences. This gives the required sum of six.

Otherwise all four colours occur. Failure now requires multiplicities $3,1,1,1$ since the total is at least six. Write $x_i$ for the row seeing $c,c_i$ in $L$, for $i=1,2,3$. Rename so $x_1$ sees $a$. Use
$$
 (x_1a,x_2c,x_3c_3),\qquad (x_1c_1,x_2c_2,x_3c).
$$
Since $b'$ sees at least two members of $L$, it sees one of $c_1,c_2,c_3$. Extend the first matching by an edge from $b'$ to $c_1$ or $c_2$, interchanging indices $2,3$ beforehand if necessary. Since $c_3$ has just one row incidence and minimum degree is two, it also sees a cover colour. Use that edge to extend the second matching. These extensions are edge-disjoint. The only unused incidence from $U$ to $L$ is $x_1c$. Thus $c_1,c_2,c_3$ are clean. Omitting any two of them gives the required cover.

## The triangle assertion

In this section write $q=|C|$ so that $b$ can name a colour. Let $T=\{a,b,c\}$ contain all colour edges and $W=C\setminus T$. If $d\le1$, no member of $W$ can have degree two or more, leaving order at most four. Thus $d\ge2$. Assume a two-list exists. Strict Hall on $W$ and $U$ gives $q-2\le d\le q-1$, with the lower bound immediate for empty $W$. Write $x=au$ for a row $x$ with list $\{a,u\}$, and similarly for triples.

If $d=q-2$, choose a colour $c$ that occurs in some list and whose opposite pair $ab$ is an edge. For a path choose a leaf by minimum degree. For a triangle use strict Hall on $U$. Match $c$ to a row, match $W$ into the others by strict Hall and add $ab$. Pay $U\cup\{c\}$, a reduction.

Thus $d=q-1$. Every colour occurs at least twice by the pair-link facts on $U$. Call those occurring twice light, the others heavy. Light colours with the same two rows are twins.

* If a two-list $x$ contains a colour $a$ meeting all edges of $J$, match $U$ into $C\setminus\{a\}$ by strict Hall. Pay the rows other than $x$ and the colour $a$. The only unpaid incidence of $x$ belongs to the matching.
* Nonadjacent light colours in a three-list $r$ must be twins. Otherwise match them to their distinct other rows. Match the remaining rows into the remaining colours by Hall. Indeed $r$ retains a neighbour, while all other remaining rows lose no neighbours and have one to spare for $r$. Pay $r$ and the other $q-2$ colours.

Two members of $W$ cannot be twins by strict Hall. Nor can three light colours be twins for $d\ge3$, since the other $d-2$ rows would see at most $d-2$ colours.

A mixed two-list $x=au$ with $u\in W$ is impossible. By the first rule we may assume $bc$ present. Use $bc,xu$ and match $(W\setminus\{u\})\cup\{a\}$ into the rows other than $x$. Nonempty subsets avoiding $a$ retain strict Hall because $x$ sees none of them. Adding $a$ to such a subset therefore preserves Hall's inequality, and $a$ alone has another neighbour. Pay the other rows and $a$.

**A two-list inside $T$.** Let $x=ab$. The first rule gives $ac,bc$. The independent set $W\cup\{c,x\}$ has size $d$, so every other row sees at least two members of $W\cup\{c\}$. If one such row $y$ sees only one member $u$ of $W$, it contains $c$ and may be assumed to avoid $b$. Use $xb,ac,yu$ and match $W\setminus\{u\}$ into the remaining rows by strict Hall, since $x$ sees none of $W$. Pay the rows other than $x,y$ and the colours $a,c$.

Otherwise every other row uses two or more members of $W$. The triangle needs at least four further incidences, so $d=5$ and the other rows have triangle entries $a,b,c,c$, each with two members of $W$. These give eight incidences in $W$. A light member of $W$ must be a twin of its triangle companion, necessarily $c$. Since the eight incidences force at least one light colour in $W$ and two cannot be twins, exactly one, say $w$, is light and the other two, $u,v$, occur three times. The rows using $a,b$ use $u,v$, and the two rows using $c,w$ split $u,v$. This is case I below.

**All two-lists lie in $W$.** Their number $s$ satisfies $s<|W|\le3$ by strict Hall. Total multiplicity above two is $3d-s-2q=d-s-2$. If a light colour belongs to just one two-list, its other row needs two heavy companions. A light companion would be its twin, also in the two-list, impossible in $W$. If $s=2$, the two distinct pairs have two colours occurring in just one pair each. At most one colour can be heavy, a contradiction.

Thus there is one two-list $uv$. Either both colours are heavy or a light one forces two heavy companions. The multiplicity count gives $d=5$ with two heavy colours of multiplicity three. Write $W=\{u,v,w\}$.

* If both $u,v$ are heavy, the two rows of $w$ cannot both equal $uvw$ by strict Hall with $uv$. Thus $w$ has a light triangle companion $c$ and they are twins. No third light colour joins them, since any such companion of $w$ would be its twin too. The other two triples contain $a,b$ together. Distributing the two remaining occurrences of each of $u,v$ gives II or III.
* If only $v$ is heavy among $u,v$, the other row of $u$ is $uvh$ for the second heavy colour $h$. If $h\in T$, then $w$ and the other two triangle colours are light on the last three rows. Since $v$ has only one place left, $w$ has a light companion, hence a twin. The third light colour cannot join these twins and cannot occur twice in the last row. Thus $h=w$. The last three rows use $a,b,c$ twice each, $v$ once and $w$ twice. If $v,w$ occur together, one row is $abc$. Otherwise each triangle pair occurs once. These give IV and V, respectively.
* If both $u,v$ are light, their other rows are $uhk,vhk$ for the heavy colours $h,k$. The other two light colours occur in both remaining rows, which split the last occurrences of $h,k$. According as $w$ is light or heavy this gives VI or VII.

In each line the matching word assigns one colour to each successive row. Pay the three named colours and the two numbered rows.

| Case | Lists in order | Matching | Paid colours | Paid rows |
|---|---|---|---|---|
| I | ab auv buv cuw cvw | bvuwc | acu | 3 5 |
| II | uv abu abv cuw cvw | vbawc | acu | 3 5 |
| III | uv abu abu cvw cvw | vabcw | abu | 4 5 |
| IV | uv uvw cvw abw abc | uvwab | acv | 2 4 |
| V | uv uvw abv acw bcw | uvbwc | acv | 2 5 |
| VI | uv abu abv acw bcw | vbawc | acu | 3 5 |
| VII | uv cuw cvw abc abw | vwcba | acu | 3 5 |

Each word uses five distinct colours. At most one triangle colour is unpaid and every unpaid row has all entries other than its assigned colour paid. Each line is a reduction even for the full triangle. This proves assertion 3.

## Relation to the global argument

The local premises of [the six formulas](checks/six-lists.py) now follow on paper. This removes the need to invoke `six-local.cpp` for these premises. The split argument also covers the implications checked by the auxiliary list-pair enumeration `representatives` in [the checking guide](CHECKING.md#3-six-branches-of-proposition-21). Both original checks remain available.

The companion [global argument](SIX-GLOBAL.md) directly rules out the configurations with one to four inactive pairs and the two all-active cases. Neither note changes any formula or verification command.
