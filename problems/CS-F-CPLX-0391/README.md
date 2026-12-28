# Is MaxCut on unit interval graphs solvable in polynomial time?

## Question

A graph is a unit interval graph if its vertices can be represented by closed intervals of equal length on the real line, with two vertices adjacent iff their intervals intersect (equivalently, the proper interval graphs). The MaxCut problem asks, given a graph $G$ and an integer $k$, whether the vertices of $G$ can be partitioned into two parts so that at least $k$ edges cross the partition. Restricted to inputs $G$ that are unit interval graphs, is MaxCut solvable in deterministic polynomial time, i.e. is it in $\mathrm{P}$?

## Known

MaxCut is NP-complete on general interval graphs (Adhikary, Bose and others, "Complexity of Maximum Cut on Interval Graphs", arXiv:2006.00061), and remains NP-complete on interval graphs of interval count two (Alexey Barsukov and Bodhayan Roy, arXiv:2203.06630 (while de Figueiredo, de Melo, Oliveira, and Silva proved NP-completeness for interval count four, Discrete & Comput. Geom. 71 (2024), 893–917)). For unit interval graphs the status is open: Boyaci, Ekim and Shalom (2017) claimed a polynomial-time algorithm, but Kratochvíl, Masařík and Novotná ("U-Bubble Model for Mixed Unit Interval Graphs and its Applications: The MaxCut Problem Revisited", arXiv:2002.08311, MFCS 2020 / Algorithmica 2021) point out a substantial mistake in that proof and conclude verbatim in their abstract: "Hence, the time complexity of this problem on unit interval graphs remains open." They give a subexponential-time algorithm for MaxCut on the broader class of mixed unit interval graphs, and a polynomial-time algorithm for subclasses with a bubble model of constantly many columns. As of December 2026 the problem is still open: subsequent work provides approximation schemes and reductions to unit interval MaxCut but no correct polynomial-time algorithm or NP-hardness proof for the exact problem. A December 2026 arXiv search (title search on interval cut problems) and a web search found no resolution. Recent 2025–2026 approximation papers — Ahn, DeHaan, Kim, and Lee (arXiv:2507.10436, APPROX/RANDOM 2025) and the November 2026 EPTAS for interval graphs (arXiv:2611.16076) — confirm that exact MaxCut on unit interval graphs remains open.

## Sources

- [U-Bubble Model for Mixed Unit Interval Graphs and its Applications: The MaxCut Problem Revisited](https://arxiv.org/abs/2002.08311)
- [Maximum Cut on Interval Graphs of Interval Count Two is NP-complete](https://arxiv.org/abs/2203.06630)
- [Complexity of Maximum Cut on Interval Graphs](https://arxiv.org/abs/2006.00061)
