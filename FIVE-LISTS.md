# A short replacement for the five-list search in Section 9

This covers the second local bound in [paper.tex, lines 1616–1629](paper.tex#L1616-L1629). It replaces the use of `assign_twice` in that bound.

**Claim.** Given five lists on six colours, each of size two or three, suppose that each colour appears at least twice. There are two systems of distinct representatives, different at every position, both using some common colour of multiplicity exactly two.

**Proof.** In the bipartite incidence graph choose two edges at each list and at most two at each colour. To see that this is possible, send two units from the source to each list, give every incidence capacity one, and give every colour capacity two to the sink. For a set $X$ of lists, let $d_X(c)$ count incidences of colour $c$ with these lists. Minimizing the capacity of a cut over the colour side, for fixed source-side lists $X$, gives
$$
 2(5-|X|)+\sum_c \min(2,d_X(c)).
$$
The sum is at least $2|X|$ when $|X|\le2$, since there is no truncation. For $|X|\ge3$ begin with all five lists, where the sum is twelve. Removing one list decreases it by at most three. Hence
$$
 \sum_c\min(2,d_X(c))\ge 12-3(5-|X|)=3|X|-3\ge2|X|.
$$
An integral maximum flow therefore selects ten distinct incidence edges. Each component of this selection is a path, an even cycle or an isolated vertex. Alternate the two matching colours on its edges. Every list now has one edge of each matching, and the two representatives differ.

At least three of the six colours have original multiplicity two, because the total incidence is at most fifteen. In the selection of ten edges at most two colours have degree below two, since the total degree deficit relative to twelve is two. Thus at least one colour of original multiplicity two has both its edges selected, one in each matching. ∎

**Use in the paper.** For $d_e=5$, the strict Hall inequality applied to all five lists gives all six colours. A colour of multiplicity one could be assigned to its unique list and the remaining four lists matched to four other colours by Hall. This matching has size five, and the five colours other than the unique colour cover all remaining edges, contradicting irreducibility. The claim applies. There are at most three two-element lists because the total incidence is at least twelve. The first matching saturates all five exterior vertices and all but one colour, so is maximal. The six colours cover its residue. After both matchings are removed, the five colours other than the common colour cover every remaining edge, including all colour-colour edges. Thus [test (7)](paper.tex#L1526-L1551) with $\ell=5$ yields $p_v\ge15$.

**Optional enumeration.** Running `python3 -IBS checks/check_five_lists.py` enumerates multisets directly using only the Python standard library. Of 575,757 multisets, 22,717 pass the multiplicity condition and 22,227 also pass strict Hall. The latter split as 5,592, 10,185, 5,580 and 870 with zero, one, two or three two-element lists. All 689,037 nonempty row-subset cuts pass. The proof does not depend on these counts. The regular and triangle subcases of Section 9 require separate verification.
