# A direct exclusion of the six cases in Section 9

We prove [Proposition 21](paper.tex#L1563-L1565). Every point transversal has size at least seven. This argument replaces [the exhaustion on eight points](paper.tex#L1663-L1702) at revision `d7d26323`. It uses [the local bounds](SIX-LOCAL.md). Together the two notes avoid the local searches and the six SAT cases of Section 9. The sixteen cases of Section 11 are separate. See the [reproduction guide](SECTIONS-9-10.md) for both routes.

## The premises

We use [the standing assumptions of Section 9](paper.tex#L1514-L1524), including the point-link bounds, the matching of inactive pairs and the condition that every five points contain an active triple. In the application to the minimal family on fourteen points, the last condition follows from [Theorem 12](paper.tex#L738-L741). The family is irreducible and has no three pairwise vertex-disjoint members.

Suppose six colours meet every member of the family, padding a smaller transversal if necessary. On the other eight points $Z$, let $E$ be the active triples and let $T=|E|$. Write $D_x,d_{xy}$ for point and pair degrees in $E$. Each triple has a list of at least two colours extending it to a member of the family. Call a list long if it has size at least four. By [Section 9](paper.tex#L1512-L1590) and the local bounds we have

$$
 8\le D_x\le17,\qquad d_{xy}\le5,\qquad
 \sum_xD_x=3T,\qquad \sum_{y\ne x}d_{xy}=2D_x.
$$

Every five points contain a triple of $E$. Inactive pairs form a matching and have degree zero. An active pair is marked if its complement splits into two triples of $E$.

* At a pair of degree $d\ge4$ with no long list through it, each end has degree at least $6+2d$. Under the same hypothesis, for $d=5$ at most three of its incident lists have size two.
* For a marked pair the two split lists and all lists at the pair have size at most three. For $d\ge2$ its ends have degree at least $6+2d$. If one split list has size three all lists at the pair have size three.
* Disjoint triples with lists of size three have equal lists whenever their complementary pair is active, by [the split argument](paper.tex#L1637-L1662).

All uses of a mark below are on pairs known to be active.

## 1. No list is long

Suppose $H$ has a long list. Choose $U\in E$ disjoint from $H$ and call the last two points $s,t$. The pair $st$ must be inactive. Every other inactive pair joins $H$ to $U$, since none is contained in an active triple. Thus $U$ is the only triple of $E$ disjoint from $H$. This uniqueness holds for every triple with a long list.

Let $B=H\cup U$, and let $q$ count the inactive pairs in $B$. For $r=s,t$ let $L_r$ be the graph on $B$ of pairs forming triples with $r$. There is no edge inside $U$, so
$$
 8\le |L_r|=D_r\le12-q.
$$

If no long list passes through $r$, all its pair degrees are at most three, since degree four or more would require $D_r\ge14$. Let $i_r$ count the edges of $L_r$ inside $H$. Since every edge meets $H$,
$$
 8\le D_r+i_r=\sum_{h\in H}d_{rh}\le9.
$$
Hence $i_r\le1$, $D_r\le9$ and each $d_{rh}\ge2$. In particular no pair from $r$ to $H$ is marked.

**Neither $s$ nor $t$ belongs to a triple with a long list.** To prove this suppose $sab$ has a long list. Its unique disjoint triple leaves an inactive pair. Since $t$ is already paired with $s$, the disjoint triple contains $t$ and the inactive pair is $h_0u_0$ with $h_0\in H,u_0\in U$. Thus $q\ge1$. The points $a,b$ cannot both lie in $H$, as this would leave two members of $U$ to accompany $t$. They cannot both lie in $U$ either, by uniqueness for $H$. Thus $a\in H,b\in U$ after renaming.

In $B\setminus\{a,b\}$ there are two members of each of $H,U$. Exactly one of the six pairs belongs to $L_t$, the pair opposite $h_0u_0$. There is no other inactive pair on these four points, since the only active triple disjoint from $sab$ contains the two points opposite $h_0u_0$. Besides the pair within $U$ and the inactive pair, three additional possible edges are therefore missing. Therefore
$$
 8\le D_t\le12-q-3\le8.
$$
Equality gives $q=1$ and both edges from $a$ to the rest of $H$ in $L_t$. Thus $i_t=2$, so a long list also passes through $t$. Moreover $u_0$ has only one neighbour in $L_t$, namely $a$. Repeat the argument starting with a long list through $t$. Since $h_0u_0$ is the only inactive pair in $B$, the same $u_0$ has only one neighbour in $L_s$.

Within $B$, a triple through $u_0$ avoids $h_0$, giving at most six choices. At least one choice is forbidden, namely $u_0$ with the two members of $B\setminus\{a,b,h_0,u_0\}$, since this would be a second triple disjoint from $sab$. Now $D_{u_0}\le1+1+5=7$, impossible.

**Conclusion.** An edge of $L_t$ inside $H$, together with $U$, would mark the pair joining $s$ to the remaining member of $H$. The same holds with $s,t$ exchanged. Thus both graphs lie in the complete bipartite graph between $H$ and $U$, each missing at most one edge. All pairs from $s,t$ to $B$ therefore have degree at least two, and none can be marked since $D_s,D_t\le9$.

Any further triple in $B$ besides $H,U$ would leave a mixed triple with two possible cross edges, at least one of which belongs to $L_t$. Together with $t$ this edge gives a disjoint triple and marks the pair joining $s$ to the remaining point. Consequently $T\le2+9+9=20$, contrary to $3T\ge64$.

## 2. Low point degrees cannot occur alone

There are now no long lists. If the largest pair degree at a point is at most three, its degree is $8,9$ or $10$. Call such a point low. A largest pair degree of four forces $D_x=14$ and all seven pair degrees equal to four. A largest pair degree of five forces $D_x=16$ or $17$.

Suppose all points are low. At a point of degree $D$ the total deficit of the seven incident pair degrees from three is $21-2D$. For $D=8,9$ a marked pair costs at least two units of deficit and an inactive pair costs three. For $D=10$ the total deficit is only one and any marked pair costs at least one. Hence there are at most two marked or inactive pairs per point, and at most eight in total.

Let $P$ count unordered disjoint pairs of triples in $E$. Each leaves a marked or inactive pair $xy$. The number of triples on its complement is
$$
 T-D_x-D_y+d_{xy}\le T-15.
$$
Indeed $d_{xy}\le1$ suffices, and otherwise a mark requires both ends of degree at least ten. Each complementary triple has only one possible partner in the six-set. Thus $2P\le8(T-15)$.

On the other hand inclusion-exclusion gives
$$
 2P=T(T-1)-\sum_xD_x^2+\sum_{xy}d_{xy}^2
 \ \ge\ \frac{37}{28}T^2-55T+640,
$$
where the last sum is over unordered pairs. Use $D_x^2\le18D_x-80$ and $\sum d_{xy}^2\ge(3T)^2/28$. Subtracting $8(T-15)$ gives a quadratic with positive leading coefficient and discriminant $-337/7$. This contradiction proves the claim.

## 3. Every pair splits often

If low and higher point degrees coexist, no point can have degree 14 or 17. Indeed a low neighbour forces a pair degree of at most three, whereas a point of degree 17 has total deficit only one from seven fives. Degree 16 permits only one low neighbour. Thus there are seven points of degree 16 and one low point, of degree eight by divisibility of $3T$. Here $T=40$. Each pair from the low point has degree at least two, as the total deficit at its other end is three. Its complement contains at least $40-8-16+2=18$ triples. More than ten triples on a six-set force a split into two of them, contradicting the degree-eight endpoint bound for marks.

Hence all degrees are $14,16,17$. Every pair has positive degree. Let $a$ count the points of degree 14. They each use degree four to every other point. They cannot be all eight by divisibility. Thus $a\le3$ by the deficit at a point of degree 16 or 17. If $a\ge2$ there is no degree 17 and $3T=128-2a$, impossible for $a=2,3$. Therefore $a\le1$ and $T\ge42$.

Fix a pair $xy$. The six remaining points have at least $T-30$ triples since $2D_x,2D_y\le30+d_{xy}$. Among their ten complementary pairs of triples, at least $T-40$ pairs are fully present. Also every $t\in E$ has at least $T-38$ disjoint triples in $E$. Indeed their number is
$$
 T-1-\sum_{x\in t}D_x+\sum_{xy\subset t}d_{xy}
   =T-1-\tfrac12\sum_{x\in t,\,y\notin t}d_{xy},
$$
and the crossing sum is even and at most $15\cdot5$.

For $T=42$ there is one point of degree 14 and seven of degree 16. A pair between two of the latter has degree at least three, since one deficit unit is spent on the degree-14 point. Thus every complementary six-set has at least thirteen triples. The crossing sum above is at most 72 since at least three crossing pairs meet the degree-14 point. Therefore in every case **each pair has at least three splits, and each triple has at least five disjoint triples**.

## 4. The lists

Let $F$ be the graph of pairs lying in some triple with a two-element list. For each edge of $F$, every split of its complement consists of two triples with two-element lists, by the marked-pair rule. In particular these triples are triangles of $F$.

Suppose $t$ has a three-element list. Each of its at least five disjoint triples leaves a different pair outside $F$. Thus the five points outside $t$ span at most five edges of $F$. If a pair $e$ in $t$ belonged to $F$, each of its splits would partition those five points into a triangle and an edge of $F$. Distinct splits give distinct partitions, since adjoining the fixed point of $t\setminus e$ to the edge recovers the split. Two distinct such partitions need at least six edges in their union. Indeed the four edges of one partition determine its components, and a distinct triangle uses at least two new edges. This contradicts the three splits. Hence $t$ is independent in $F$.

Now an edge of $F$ disjoint from $t$ would force two disjoint triangles covering the three independent vertices of $t$, impossible. Every edge of $F$ therefore meets $t$, and none lies inside $t$. Consequently $F$ has no triangle, so there is no two-element list.

If instead every list has size two, some pair has degree five since $3T\ge126>4\cdot28$. It would have five two-element lists, contradicting the bound of three.

It remains that all lists have size three. Join disjoint triples in $E$. This graph is connected. Otherwise take a component of size at most $T/2$ and a triple $t$ in it. At least five triples on the other five points belong to that component. A triple in another component must meet $t$ and each of these five triples. If it uses one point of $t$, its two other points have at most five choices as a pair, since their complementary triple on the five points cannot be any of the five chosen triples. If it uses two points of $t$, the remaining point has at most one choice, since five distinct triples on five points cannot have two common points. This allows at most $3\cdot5+3=18$ triples outside the component, whereas at least $T/2\ge21$ are required.

All pairs are active, so connectedness forces all lists to agree. For an exterior point $v$, five colours containing the common list meet every triple of its point link. A triple using one colour uses one from the common list and any triple using two or more meets the five automatically. This contradicts [the point-transversal bound](paper.tex#L1514-L1524), proving Proposition 21.

## Correspondence with the six formulas

The proof also gives the contradictions in the [original case split](checks/six-lists.py#L54-L103). Use only marks forced by disjoint active triples with an active complementary pair. The formula may set additional mark flags. The argument through the connectivity proof uses just the list-size flags and the forced implications. In cases 1–4 an inactive pair contradicts the positive pair degrees from Section 3 above. Case 5 prescribes a two-list, excluded in Section 4. In case 6 the formula requires two nonempty classes of active triples with no disjoint pair across the classes. Connectivity alone rules out that partition. This last contradiction requires no reconstruction of individual colour lists from Boolean variables.
