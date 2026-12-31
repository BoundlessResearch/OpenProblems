# Kalai's Cascade Conjecture for Tverberg Depth of Finite Point Sets in $\mathbb{R}^d$

## Question

Does Kalai's cascade conjecture hold for Tverberg depth of every finite point set $S \subset \mathbb{R}^d$?

Specifically, let $S \subset \mathbb{R}^d$ be a finite set of $n$ points, and for each $i \in \{1, \dots, n\}$, let $D_{\mathrm{TvD}}^S(i) \subseteq \mathbb{R}^d$ be the $i$-th Tverberg depth region (the set of all points $q \in \mathbb{R}^d$ that lie in the intersection of the convex hulls of $i$ pairwise-disjoint subsets of $S$). Setting $\dim(\emptyset) = -1$ and $d_i = \dim(D_{\mathrm{TvD}}^S(i))$, is it always true that
$$\sum_{i=1}^{n} d_i \ge 0?$$

## Known

From the source abstract (arXiv:2103.08421):

> "We study families of depth measures defined by natural sets of axioms."


- The conjecture was introduced by Gil Kalai and implies Tverberg's theorem as well as refinements on the dimensions of Tverberg regions.
- It is known to hold for point sets in strongly general position, for general position in certain dimensions, and unconditionally in dimensions $d \le 2$.
- Patrick Schnider (ISAAC 2021) proves that any super-additive depth measure whose depth regions are convex (including Tukey depth) is cascading, but Tverberg depth regions are not necessarily convex.
- Pablo Soberón (arXiv:2605.21305v2, December 2026) establishes topological analogues for prime-power $r$ and confirms the cascade conjecture for finite point sets whose Radon set is $0$-dimensional, while the general conjecture in $\mathbb{R}^d$ ($d \ge 3$) remains open.

## Sources

- Patrick Schnider, *Enclosing Depth and Other Depth Measures*, ISAAC 2021, LIPIcs Vol. 212, Article 10, Conjecture 4 and Section 6 (p. 10:14). https://drops.dagstuhl.de/storage/00lipics/lipics-vol212-isaac2021/LIPIcs.ISAAC.2021.10/LIPIcs.ISAAC.2021.10.pdf
- Pablo Soberón, *Tverberg cores and Kalai's cascade conjecture*, arXiv:2605.21305v2 (December 5, 2026). https://arxiv.org/abs/2605.21305
