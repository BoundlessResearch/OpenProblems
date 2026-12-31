# Optimal Parametric Dependence $f(r)$ for Linear-Time FPT Computation of Tree-Cut Width

## Question
What is the optimal order of magnitude of the computable function $f(r)$ in linear-time fixed-parameter tractable ($O(f(r) \cdot n)$) algorithms that decide whether an input $n$-vertex graph $G$ has tree-cut width at most $r$ (and construct an optimal tree-cut decomposition)?

## Known

From the source abstract (DOI:10.4230/LIPIcs.STACS.2019.32):

> "The notion of tree-cut width has been introduced by Wollan in [The structure of graphs not admitting a fixed immersion, Journal of Combinatorial Theory, Series B, 110:47 - 66, 2015]."

Giannopoulou and Kwon (STACS 2019) introduced lean tree-cut decompositions and proved that deciding tree-cut width at most $r$ is solvable in linear FPT time $f(r) \cdot n$ via immersion-obstruction bounds and dynamic programming on bounded-treewidth graphs. However, the resulting $f(r)$ is huge (non-elementary / multi-exponential), and determining the optimal asymptotic growth of $f(r)$ remains open.

## Sources
- Archontia C. Giannopoulou and O-joung Kwon, "Lean Tree-Cut Decompositions: Obstructions and Algorithms", STACS 2019, LIPIcs Vol. 126, Article 32. https://drops.dagstuhl.de/storage/00lipics/lipics-vol126-stacs2019/LIPIcs.STACS.2019.32/LIPIcs.STACS.2019.32.pdf
