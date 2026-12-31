# Is Maximum Independent Set solvable in polynomial time on graphs of twin-width at most 3?

## Question

For a graph $G$, contract vertices step by step into parts of a partition, starting from singletons; two distinct parts are joined by a red edge if the edges of $G$ between them are neither all present nor all absent. $G$ has twin-width at most $d$ if some sequence of contractions down to a single part keeps every part's red degree at most $d$ throughout; $\mathcal T_d$ is the class of such graphs. Is there a polynomial-time algorithm that, given a graph $G\in\mathcal T_3$ (without a contraction sequence) and an integer $k$, decides whether $G$ has an independent set of size $k$?

## Known

Bonnet (Coloring Hardness on Low Twin-Width Graphs, arXiv:2512.23680v2) proves Min Coloring NP-hard on $\mathcal T_3$ and asks, Question 5: "Is Max Independent Set on $\mathcal T_3$ in P?" He notes that membership in $\mathcal T_2$ and $\mathcal T_3$ is open while membership in $\mathcal T_4$ is NP-hard, and that $\mathcal T_3$ excludes a fixed planar graph as an induced minor, so Question 5 is a special case of the question whether MIS is polynomial on every class excluding a planar induced minor. That general question (Dallard, Milanič and Štorgel) was answered negatively by Bonnet and Chang (Max Independent Set Remains NP-hard when Excluding a Planar Induced Minor (and More), arXiv:2609.11285v2, November 2026), who show MIS NP-hard on graphs excluding the $5\times5$ grid as an induced minor; their Table 1 still marks MIS on $\mathcal T_3$ as open ("?"), with MIS in P on $\mathcal T_1$, in P on $\mathcal T_2$ when a 2-sequence is given, and NP-complete on $\mathcal T_4$. Bonnet, Dumas and Duron (Independent Set Hardness in Graphs of Bounded Twin-Width and Low-Radius Merge-Width, arXiv:2607.00244v1) show that an $n^{\gamma/(\log\log n)^2}$-approximation for MIS on $\mathcal T_4$ would refute ETH, even with a 4-sequence given; this does not settle $\mathcal T_3$. A December 2026 arXiv and web search found no resolution. Related site entries: CS-F-CPLX-0112 asks whether MIS is quasipolynomial on every planar-induced-minor-free class; a positive answer would give a quasipolynomial (not polynomial) algorithm on $\mathcal T_3$. the Bonnet–Hickingbotham conjecture asks for a PTAS on every $H$-induced-minor-free class, which would give a PTAS on $\mathcal T_3$. NP-hardness on $\mathcal T_3$ would refute neither, and a polynomial algorithm on $\mathcal T_3$ would not settle them. CS-F-GRPH-0533 concerns recognising $\mathcal T_2$ (and $\mathcal T_3$).

## Sources

- [Coloring Hardness on Low Twin-Width Graphs](https://arxiv.org/abs/2512.23680)
- [Max Independent Set Remains NP-hard when Excluding a Planar Induced Minor (and More)](https://arxiv.org/abs/2609.11285)
- [Independent Set Hardness in Graphs of Bounded Twin-Width and Low-Radius Merge-Width](https://arxiv.org/abs/2607.00244)
