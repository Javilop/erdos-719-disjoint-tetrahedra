# From a minimal counterexample to the 22 refuted formulas

The claim is [Theorem 1](paper.tex#L83-L86). Triple covers and triple-disjoint packings are compared in a **full** family of four-sets. In each component, no three rows can be vertex-disjoint. The packing in the conclusion can use a vertex repeatedly.

This supplement leaves the article, the finite case generators and the refutations unchanged. It addresses the translation question in the [December 20 review](https://erdosproblemaday.com/submission/fzpt5t). The reviewer had already checked the finite runs and the tree extension. The main proof still requires the written arguments and the four cited inputs.

## Fast checks and their scope

Run with Python 3.10 or later from the repository root.

```sh
python3 -B checks/translation.py
```

[The translation audit](checks/translation.py) reads back the actual DIMACS files, checks the 22 original input digests from [the replay log](logs/sat.txt) and assigns a justification to every clause. It also checks the two-list calculation and the small orbit counts described below. It runs without a SAT solver. The [local transcript](logs/translation.txt) gives the count per branch and rule.

The check is **one-way**. For a hypothetical counterexample, pick the stated normal form, use the actual incidences and assign the auxiliary variables their mathematical meanings. Every generated clause must hold. An omitted implication would only allow extra assignments. A new unsupported clause could exclude a real witness, so the audit rejects every unclassified clause. The separate [two replayers](checks/fourteen.md) check unsatisfiability, starting from the files with those digests.

The audit uses the generators for the formulas and the variable names. It constructs a separate dictionary of implications using sets of point labels and integer thresholds. It shares the profile data, which the graph job regenerates from scratch. It does **not** prove that the paper's combinatorial premises hold. The branches of that argument and the exact places where they enter are listed here.

With Lean 4.33.1 on the path, run `bash ci/formal.sh`. In addition to [the six original declarations](formal/Steps.lean), [Reductions.lean](formal/Reductions.lean) checks fourteen implications against their explicit hypotheses. It uses Init and Steps. The verification compares each list of axioms, runs a fresh kernel replay and tries nine altered reductions as well as the five original mutations. In particular, a numerical premise taken from a graph enumeration remains an input to a Lean implication.

## 1. Why the support has exactly fourteen points

1. [Section 2](paper.tex#L149-L200). Use the active points of a smallest full counterexample. Every row has a face. If all faces of a four-set occur in one component, fullness first puts the row in the family, and a shared face then puts it in that component. A row deleted by paying a face cannot reappear in the closure, because that face disappears from the shadow. See `componentFull`, `paidFull` and `noDefect`.
2. Suppose a nonempty packing of size $m$ and all its contacts can be covered for $3m$. Delete through those paid faces. Every surviving packing extends by the $m$ rows, so if the original packing bound is $p$, the new one is at most $p-m$. Minimality pays $3(p-m)$ for the rest. The proof of `noCheapReduction` uses the actual survivors, which can be a proper subset of the rows free of contact. The [link formalization](https://github.com/Javilop/erdos-719-five-points/tree/1feddd4c59fa54e1ac4c2e87a89a337fee2135f3/formal-links) covers the next lifting and expansion steps.
3. At a point $x$, a weak reduction in its triple link would lift to such a packing. Pay the opposite faces in the packing and the covering pairs extended by $x$. The three link results in the table below now give $p_x\ge11$, a point transversal number at least six and a pair-cover cost at least $2p_x+1$ after removing **any** maximum packing.
4. [Theorem 5](paper.tex#L263-L477) supplies a maximum packing violating that last bound on at most eleven points. Thus each point has at least twelve active neighbours. On $n$ active points there are at most $n-13$ inactive neighbours at each vertex. This gives degree at most two at order at most fifteen in [Lemma 18](paper.tex#L1107-L1111) and a matching at fourteen in [Section 9](paper.tex#L1512-L1524). See `missingDegree`.
5. [Theorem 8 and Lemma 11](paper.tex#L558-L735) exclude three pairwise nonadjacent active points and give the separated or mixed palette alternative. [Theorem 12](paper.tex#L738-L974) forces an active triple on each five points. [Proposition 19](paper.tex#L1257-L1385), including the order-fifteen enumeration, gives $n\le14$.
6. The fourth input in the table excludes $n\le13$. Indeed a defect would be an omitted row all of whose faces occur. Fullness forbids even one, so the defect count here is zero. This uses the order of the active set after reduction.
7. At fourteen, [Corollary 16](paper.tex#L1060-L1068) gives one row $A$ with four strong faces. For **every** row $B$ disjoint from it, [Proposition 20](paper.tex#L1386-L1510) says that the active triples on the remaining six points intersect. The last contradiction is [Proposition 23](paper.tex#L1851-L1858), which rules out just such an $A$. It uses Proposition 21 and Lemma 22.

| Input at the cited revision | Exact use |
| --- | --- |
| [Five points, Theorem 1](https://github.com/Javilop/erdos-719-five-points/blob/09bb601b8e7363afd62d5fd93546706fcd8ee24c/paper.tex#L92-L95) | A nonempty link with a point transversal of size at most five admits a weak reduction. Links are nonempty because points are active. |
| [Through nine, Theorem 1](https://github.com/Javilop/erdos-719-link-covers/blob/6929656f4423321bcf5b69bb7e81b2a28060f6a1/nine.tex#L69-L71) | For $p\le9$ the whole triple family costs at most $2p$ pairs. This also pays for small residual families in the two-matching and private-triple tests. |
| [Through ten, Theorem 1](https://github.com/Javilop/erdos-719-twenty-one/blob/d1c9acaa57a057d07856ca05bff1587b2617641f/paper.tex#L59-L65) | For $p\le10$ some maximum packing leaves a remainder costing at most $2p$. Every unselected triple touches a maximum packing. |
| [Shadow defects, Section 1, unnumbered theorem](https://github.com/Javilop/erdos-719-shadow-defects/blob/ed04e9db8481d575e013522ea854dcaa6602c6a1/paper.tex#L45-L68) | On at most thirteen active points, at most 36 defects suffice for the desired factor of three. No bound on packing size is required. |

Two compressed steps in the written argument merit clarification.

* In [Lemma 4](paper.tex#L243-L259), a tree with a perfect matching of size $s$ has $2s-1$ edges. Pay one endpoint for each of the $s-1$ unmatched edges. In each other tree an independent set of size $s$ exceeds half its order $v$, so paying its complement costs $v-s\le s-1$. Strict Hall matches the union of the latter sets. It cannot consume a vertex in a different surviving tree, and the deleted vertices are all paid. With $t$ trees the bill is at most the matching size minus $t$ plus $k$. The declarations `savesOne`, `treeLedger` and `treeCount` check this accounting given the tree choices and irreducibility inequality. The matching-existence arguments remain in the paper.
* At [the end of Proposition 20](paper.tex#L1481-L1506), read “sees everyone except the other” as “sees everyone except possibly the other”. The triples $afg,bfg$ and two indicated indices for each of $a,b$ supply every required adjacency. No absence of the edge $ab$ is needed for the conclusion about the neighbours of $i\in Z$.

## 2. Interpreting counters

The same arithmetic suffices for both generators. Assign threshold $t$ of a node with sum $s$ the truth value $s\ge t$. A positive lower threshold $i$ on the left and $j$ on the right gives threshold $i+j$ on the parent. Upper bounds $i,j$ exclude threshold $i+j+1$. A premise at an actual maximum can be omitted. Truncation alone does not justify omitting it. In Section 9 one child is the next Boolean summand. In Section 11 the children are the two halves. Only values up to the cap are represented.

The audit rebuilds the two trees of counters, checks names are assigned once, and uses these implications and weakening by a redundant stronger alternative. See [the common addition rule](checks/translation.py#L92-L141) and the Lean equivalence `sumCriterion`. Repeated entries in the input to a sum count repeatedly. In particular `hp` uses each threshold of $z_v$ twice.

## 3. Six branches of Proposition 21

Take a six-point transversal, padding if necessary. Its complement consists of eight points. For a triple $t$ on those points, $E_t$ means active. Its list consists of the extensions to the transversal. The flags `L` and `H` mean size exactly two and at least four, respectively, and imply activity. An active triple has at least two extensions. The degrees $D_v,d_e$ count incident active triples.

| Rule in [the eight-point audit](checks/translation.py#L177-L248) | Reason |
| --- | --- |
| Five points, point cover, strict Hall | Every five points contain an active triple. The 15 pairs of the transversal and $D_v$ further pairs cover the link at $v$, so $D_v\ge 2p_v-14\ge8$. Strict Hall gives $d_e<6$ on active pairs and inactive pairs have zero degree. |
| Absent matching and sorted degrees | The inactive pairs form a matching. Fix them successively at $01,23,45,67$. Sort the ends of each pair, the pairs by their lower degree and the unpaired points separately. This gives cases 1 to 4. |
| Marked and short packing | Mark an active pair $e$ when its complement splits into two active triples. With short lists only, $p_v\ge 10+d_e$ for $d_e=4,5$ and for a marked $e$ with $d_e\ge2$. The exceptional complete six-colour graph at degree three is impossible for a mark. Combine with the point-cover bound to get $D_v\ge6+2d_e$. At degree five at most three lists have size two. These local inputs use [six-local.cpp](checks/six-local.cpp). |
| Split, triangle and lists at a mark | For complementary triples $t,u$ and any colour edge $f$ of the link, the lists outside $f$ cannot have distinct representatives. At least two such edges exist. Both lists have size at most three. A three-element list forces the other inside it and all edges inside its triangle. This gives the extra degree and list restrictions from the triangle calculation. The two-point cover excludes degree zero by strict Hall. For an active $ez$ with $z\in t$, apply the same split to $ez,u$ using the active complementary pair in $t$. This forbids a long list at $e$. |
| No inactive pair | Every active triple has a disjoint active triple by the five-point condition. Case 5 fixes a size-two list at $012$. In case 6 every list has size three. They cannot all agree, since five colours could then meet the entire point link. Disjoint triples have equal lists. Put one list class containing $012$ in `C` and the others in `B`. Both classes are nonempty and no cross pair is disjoint. Sort within $012$ and its complement separately. |

The auxiliary calculation `representatives` tries all 57 possible lists of size at least two at each position and all 15 edges. Among the 3,249 ordered list pairs, 365 permit at least two edges. In each such case it checks the two-point cover and the triangle implication. This enumeration is separate from the local packing bounds.

## 4. Sixteen branches of Proposition 23

Work on $Y=V\setminus A$ of size ten. Use $E$ for the active triples on $Y$ **including** those whose only extensions are in $A$. Use $K$ for the rows contained in $Y$. By fullness, $b\in K$ exactly when all four faces of $b$ belong to $E$. Each row in $K$ leaves an intersecting family of active triples in its six-point complement. The rows of $K$ intersect one another since they all avoid $A$. Each pair misses a row by Proposition 21. For each distinct $v,w$, some row contains $v$ and avoids $w$, or $A$ together with $w$ would cover $T_v$. Each vertex occurs in at least seven rows by [Lemma 22](paper.tex#L1704-L1850).

### Choosing the branch

Write $k_t$ for the number of extensions of $t$ in $K$. A row disjoint from $t$ contains every such extension, so $k_t\le4$ unless $t$ meets all rows. Let $s$ be the maximum on triples meeting all rows, with zero used if none exist.

| Branch | Normalization and restrictions |
| --- | --- |
| H63, H52, H42, H41, H31, H30 | When $s\ge3$, pick a maximizing transversal $012$. Two disjoint active triples $345,678$ exist outside by Lemma 18. An extension at 9 would violate the complement condition. The split between these triples is $(h,s-h)$ with $h\le s-h\le3$. The six possibilities are exactly `hCases`. At $s=3$ a triple of degree four must have a disjoint row. |
| M40 | For $s\le2$, write $m=\max k_t$. At $m=4$, one triple has four extensions, which form a disjoint row. |
| M31, M32, M33 | At $m=3$, maximize the number $h$ of avoiding rows over all triples of degree three. All those rows contain the same three extensions, so $1\le h\le3$. Normalize the fourth points. Another degree-three triple cannot have more than $h$ avoiding rows with a common triple. |
| M21, M22, M23 | At $m=2$, suppose a double has an avoiding row. If two rows avoid one double, both contain its extensions $34$. The two remaining pairs coincide in one or zero points, giving M22 or M23. Among all 45 choices the counts are 30 and 15. Otherwise enforce the single-row restriction M21. |
| M24, M25 | If all doubles cover $K$, the normalization of the H cases gives both extensions in one triple or one in each. |
| M10 | At $m=1$ the initial rows meet in one point. If all rows met pairwise in at least two points, the [argument in the paper](paper.tex#L2077-L2086) gives either a two-point cover or three disjoint pairs, with exterior rows choosing one point per pair. Fixing another exterior row leaves only four of the eight choices, fewer than the required seven. For each pair the exterior graph is a matching. Thus $2j_e\le d_e\le j_e+3$. For $d_e=5$ this forces $j_e\le2$, which with $p_v\le13$ would give $d_e\le4$ by [the small-graph test](paper.tex#L1751-L1764). Thus $p_v\ge14$ at both ends. See `mTen` for the integer deductions. |

### Assigning the auxiliary counts

The following are sufficient meanings for [the ten-point audit](checks/translation.py#L270-L462). Several are used only through lower bounds.

| Variables | Assignment and implication |
| --- | --- |
| $J_v,D_v,d_e,j_e,k_t$ | Row degree at a vertex, active triple degrees at a vertex and pair, row degrees at a pair and triple. If $e$ is active its pair link has at least five vertices and at most four in $A$. Thus some triple through it lies in $Y$. Two pairs with a common endpoint cannot both have degree zero. |
| $P_v,L_t,B_e$ | Set $P_v=z_v=\min(3,p_v-11)$. Count extensions of $t$ to $A$ up to three in $L_t$. Count the union of such colours over $t\supset e$ in $B_e=b_e$. An active triple has at least two extensions in all. At $d_e\le2$ there is at most one extension in $Y$ and the small pair graph gives at least three in all. At $p_v=11$ completeness gives at least four. These are precisely the extra lower bounds in [the local argument](paper.tex#L1872-L1909). |
| $W_u,R_e$ | Take the maximum $L_t$ over disjoint $t$ leaving a row $Y\setminus(t\cup u)$ in $K$. Take the maximum of $W_u$ over $u\supset e$ for $R_e$. Use zero for an empty maximum. |
| $H_v$ | Count the pairs of $A$ inactive with $v$. A colour extending a witnessing $t$ forbids the corresponding replacement of a point in $A$. With zero missing pairs all four replacements are possible. With one missing pair at least two are possible. Thus $W_u\ge1,3$ forces $H_v\ge1,2$ respectively at each $v\in u$. |
| Full pair | At $R_e\ge r$ the internal edges must contain all $r$ forced colours. For $r=1,2,3$ they have at most $3,1,0$ choices. For $e=xy$ every other pair among the $b_e$ colours must be missing at $x$ or $y$ by fullness. The split into threshold clauses is `splitLoss`. |
| Pair profiles | The graph job regenerates the [16 rows](checks/fourteen-profile.cpp). The audit reindexes the 25 cells per row by exact $d_e,b_e$, uses $R_e\ge r$ and $p_v\le i$ at either endpoint, with $i=14$ unrestricted. The value 40 rules out the premises. Other positive entries are lower bounds on $j_e$. The general tree inequality and the special degree-six check come from Section 10. |
| $G_v$ | Take the maximum of zero, the star gains $d_{vx}-b_{vx}$ and the two-vertex gains $d_{vx}+d_{vy}-10$ when both degrees are at least seven. The cover has cost at most $6-H_v+D_v-G_v$. Comparing to $2p_v+1$ gives $D_v\ge17+2z_v+H_v+G_v$. In H the 21 pairs in $A\cup Q$ similarly force at least $2+2z_v$ triples through an exterior point inside $Y\setminus Q$. |
| M, `tight` | Let $g=\max(d_{vx}-4,0)$, or zero for the original cover. Set the flag exactly when $D_v\le17+2z_v+H_v+g$. The chosen cover costs $6-H_v+D_v-g$. The lower bound forces equality with $2p_v+1$ and forces $z_v=p_v-11$, as verified by `tightCost`. Each outside pair then needs a private triple, or two if $p_v\le12$. Among the extensions only colours and the possible star point can supply these witnesses. See `privateThresholds`, with an explicit injective coding hypothesis on those witnesses. |

The branch sets may overlap. Only coverage is needed. The audit classifies 2,836,777 clause occurrences in the 22 files and tries 120 unsupported changes. A rejected change shows that the dictionary distinguishes the tested formulas. It does not decide the truth of a modified combinatorial claim.

## Credit and limits

Javi Lopez coordinated this supplement. OpenAI Codex (GPT-6) developed the additional Lean proofs, clause audit, tests and guide. Claude independently read the argument and identified compressed steps for clarification. The graph and list computations, the proof of their applicability in the paper, and the four cited inputs remain part of the proof. Neither this supplement nor a successful run constitutes an independent human review.
