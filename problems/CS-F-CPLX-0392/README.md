# Can Tinhofer's compact graphs be recognized in polynomial time?

## Question

A graph $G$ on $n$ vertices with adjacency matrix $A$ is *compact* (Tinhofer, 1991) if its fractional automorphism polytope $\{X \text{ doubly stochastic} : AX = XA\}$ is integral, i.e. every such $X$ is a convex combination of permutation matrices of automorphisms of $G$. Given a graph $G$ (as an adjacency matrix), can one decide in deterministic polynomial time whether $G$ is compact? That is, is the language of compact graphs in $\mathrm{P}$?

## Known

Compact graphs are those for which isomorphism testing can be done by linear programming (Tinhofer). Arvind, Koebler, Rattan and Verbitsky (*Graph Isomorphism, Color Refinement, and Compactness*, arXiv:1502.01255; Computational Complexity 2017) write verbatim in the abstract: *"However, the problem of characterizing and recognizing compact graphs in polynomial time remains an open question."* They show that amenable graphs (those distinguished from every non-isomorphic graph by color refinement) are recognizable in time $O((n+m)\log n)$ and are all compact, and that recognizing compact graphs (and the related Tinhofer, Refinable, Discrete and Amenable-type classes of the Tinhofer-Godsil hierarchy) is P-hard, which gives the only known complexity lower bound for compactness. As of December 2026 no polynomial-time recognition algorithm and no stronger hardness result is known: arXiv searches (title search on "compact graphs", all-field search on Tinhofer and compact) and a web search turned up only related work, e.g. Baptista, Coutinho, Godsil, and Schmidt (arXiv:2606.13928, June 2026), which studies a quantum analogue of compactness and shows a quantum compact graph is classically compact, without addressing recognition complexity. The problem is central to the study of graph isomorphism, color refinement and Weisfeiler-Leman equivalences, and fractional relaxations of isomorphism. (See also arXiv:2605.19702, May 2026, on the distinct $k$-Tinhofer hierarchy.)

## Sources

- [Graph Isomorphism, Color Refinement, and Compactness (Arvind, Koebler, Rattan, Verbitsky)](https://arxiv.org/abs/1502.01255)
- [Compact graphs and quantum automorphisms (Baptista, Coutinho, Godsil, Schmidt)](https://arxiv.org/abs/2606.13928)
