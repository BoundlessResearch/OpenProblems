# Can the diameter of an arbitrary disk graph be computed in truly subquadratic time?

## Question

Given $n$ closed disks in the plane with arbitrary centres and radii, let $G$ be their intersection graph (unweighted). Is there an algorithm computing the exact diameter of $G$ in $O(n^{2-\varepsilon})$ time for some fixed $\varepsilon>0$?

## Known

Chan, Chang, Gao, Kisfaludi-Bak, Le and Zheng (Truly Subquadratic Time Algorithms for Diameter and Related Problems in Graphs of Bounded VC-dimension, FOCS 2025, arXiv:2510.16346) compute the diameter of unit-disk graphs in $\tilde O(n^{2-1/18})$ time and extend this to $n^{o(1)}$ distinct radii; their Section 13 asks: "Is there a truly subquadratic algorithm for computing the diameter of arbitrary disk graphs?", noting that the general case appears more difficult. De Berg, Jansen and Lamme (Single-Source Shortest Paths and Almost Exact Diameter in Pseudodisk Graphs, arXiv:2604.23171, April 2026) compute the diameter of arbitrary pseudodisk graphs, hence of arbitrary disk graphs, up to additive error $2$ in $\tilde O(n^{2-1/14})$ expected time, and exactly in $O(n^2\,\mathrm{polylog}\,n)$ time; the exact subquadratic question remains open. The ICALP 2026 survey of the same group (Charting the Diameter Computation Landscape on Intersection Graphs in the Plane, arXiv:2605.10692) treats unit disks, squares, segments and triangles, not general radii. Related entries: near-linear diameter of planar graphs (CS-B-ROUT-0019), maximum clique in disk graphs (CS-B-WIRE-0007). arXiv searches (titles with "disk graphs" and diameter; abstracts with "disk graphs", diameter and subquadratic) and a web search in December 2026 found no exact truly subquadratic algorithm.

## Sources

- [Truly Subquadratic Time Algorithms for Diameter and Related Problems in Graphs of Bounded VC-dimension](https://arxiv.org/abs/2510.16346)
- [Single-Source Shortest Paths and Almost Exact Diameter in Pseudodisk Graphs](https://arxiv.org/abs/2604.23171)
- [Charting the Diameter Computation Landscape on Intersection Graphs in the Plane](https://arxiv.org/abs/2605.10692)
