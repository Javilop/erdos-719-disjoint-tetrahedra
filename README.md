# Covering tetrahedra without three vertex-disjoint members

**Javi Lopez · 20 December 2026**

[Paper](paper.pdf) · [LaTeX](paper.tex) · [Public verification](https://github.com/Javilop/erdos-719-disjoint-tetrahedra/actions/workflows/check.yml) · [Erdős #719](https://www.erdosproblems.com/719)

Four points form a tetrahedron when all four of their triples are present. Write *m* for the maximum number of tetrahedra one can select without repeating a triple. **If no three tetrahedra are vertex-disjoint, at most 3m triples suffice to hit every tetrahedron.** The factor three is sharp on five points.

The packing counted by *m* may reuse vertices and pairs. Its size can be arbitrarily large under the hypothesis. The proof uses the family of **all** tetrahedra of a triple system.

- **Theorem 1** allows the vertex-disjointness condition to be tested separately in each component formed by sharing triples.
- **Corollary 2** gives the corresponding partial result on the Erdős–Sauer decomposition problem. A maximum packing saves three parts per tetrahedron. Deleting a cover leaves a tetrahedron-free triple system.
- **Corollary 24** permits bags indexed by a tree with at most three shared triples across each edge cut. Only individual bags have to satisfy the hypothesis. Section 13 gives an example with arbitrarily many vertex-disjoint tetrahedra in a single component.

Section 1.1 compares this with [point transversals](https://github.com/Javilop/erdos-719-five-points/tree/09bb601b8e7363afd62d5fd93546706fcd8ee24c). It gives systems above the Turán number that escape the two earlier point conditions.

## How to check the proof

### Alternative proofs for Sections 9 and 10

The [reproduction guide](SECTIONS-9-10.md) gives the reading order, commands and expected results. These supplements leave the paper, its verifier and all 22 original refutations in place.

- **Section 9, Proposition 21.** The [local bounds](SIX-LOCAL.md) and [eight-point argument](SIX-GLOBAL.md) prove that a point transversal needs at least seven points. This proof avoids the local searches and the six SAT cases. For degrees two and three it uses a two-point cover of the colour graph, available at every marked pair. [Two matchings from one integral flow](FIVE-LISTS.md) gives a separate proof of the five-list bound.
- **Section 10, Lemma 22.** The [degree argument](PROJECTION-PROFILES.md) derives the three surviving profiles by hand. The small induced graph restrictions still need a finite check. A [standalone C++17 program](checks/projection-direct.cpp) checks them directly on marked graphs. The original paper supplies the final packing of twelve triples.

The graphs job also runs the new program with witness checks and a five-minute step limit. The sixteen cases of Section 11 and their separate pair-profile table are unchanged.

### Original article and checks

The [December 24 guide](CHECKING.md) follows the written reductions and states the hypotheses of the four external inputs. Its [clause audit](checks/translation.py) assigns each of the 2,836,777 original SAT clauses to a consequence of the stated conditions. Run `python3 -B checks/translation.py` without a solver. The [transcript](logs/translation.txt) gives the totals by rule and branch. This checks translation conditional on the written combinatorial arguments.

A separate [verification guide](VERIFICATION-GUIDE-fzpt5t.md) explains why a counterexample would satisfy one of the 22 refuted formulas. Its companion [fz-profile.cpp](fz-profile.cpp) recomputes the 400 pair-profile entries in `checks/fourteen.py` by a different method; the guide gives the command. A [premise map for Sections 3–12](PREMISE-MAP-fzpt5t.md) gives, for each numbered statement, where it is stated, the exact premises it uses and where its conclusion is used next, and marks the external inputs (55t8hy, 6tb3g3, xhqdnr, u3qaa6).

The argument uses written mathematics and finite computations. Sections 2–8 reduce the size of a minimal obstruction. Sections 9–12 exclude the remaining order, fourteen. The paper cites the precise earlier results it uses, with links to their proofs and checks.

Run from the root of this repository with Python 3.10 or later, Node.js 18 or later, a C++17 compiler (GCC or Clang), nauty 2.9.3 (`geng`) and CaDiCaL 2.1.2 (`cadical`). Keep assertions enabled. The Python and JavaScript checks need no third-party packages. Set `CXX`, `GENG` and `CADICAL` to executable paths if necessary. [The build script](ci/tools.sh) pins the two source archives and their SHA-256 digests.

```sh
# On Linux. On macOS use shasum -a 256 -c SHA256SUMS.
sha256sum --check SHA256SUMS
python3 -B verify.py graphs
python3 -B verify.py sat
```

- [Graph checks](logs/graphs.txt) include the eleven-point computation, a count by number of edges from Burnside's lemma, the three-link cuts, two enumerations for the strong-face bound and the seven-point tables. See [eleven points](checks/eleven.md) and [three links](checks/cross.md).
- [SAT checks](logs/sat.txt) regenerate six formulas in Section 9 and sixteen in Section 11. Two separate C++ checkers replay all 22 refutations. Each must also reject six altered inputs. The driver releases the proof files as it goes. [Reproduction notes](checks/fourteen.md) give the branch counts and commands to retain the certificates. Allow 3 GB of free space if retaining them.
- To split the SAT check, replace `sat` by each of `six`, `H` and `M`. A single `python3 -B verify.py` runs the graph and SAT checks in sequence. The logs here come from a local run. Elapsed times and solver traces can vary.

### Lean 4

With Lean **4.33.1** and `leanchecker` on your path, run `bash ci/formal.sh`. This compiles [Steps.lean](formal/Steps.lean) and [Reductions.lean](formal/Reductions.lean) in a temporary directory, compares twenty axiom reports, replays both modules in a fresh kernel and checks fourteen altered statements. [Local log](logs/reductions.txt). The additional lemmas cover fullness, the minimality reduction, tree accounting, counter thresholds and selected implications from Sections 9 and 11.

Lean verifies the two successive packing argument and the two private triples required per paid pair in the stated tight-cover setting. It works in an abstract incidence system with explicit hypotheses, including the small packing bound. The first argument reuses the [earlier formalization](https://github.com/Javilop/erdos-719-five-points/blob/09bb601b8e7363afd62d5fd93546706fcd8ee24c/formal/Two.lean). **The formalization is partial.** The [Lean 4.36 link proof](https://github.com/Javilop/erdos-719-five-points/tree/1feddd4c59fa54e1ac4c2e87a89a337fee2135f3/formal-links) derives irreducibility and strict expansion in pair links from the precise minimal-counterexample hypotheses of Section 2. The graph arguments, enumerations and overall deduction use the paper and the separate programs. The guide spells out what each new check assumes.

## Authorship and licenses

Javi Lopez used OpenAI Codex extensively in the research, proof development, review, programming and writing. The paper and original explanatory material are under [CC BY 4.0](LICENSE-DATA). The code is under the [MIT license](LICENSE). External tools retain their own licenses. Please cite the article and the exact code revision used for verification.
