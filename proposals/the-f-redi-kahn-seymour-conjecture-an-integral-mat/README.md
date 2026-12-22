# The Füredi–Kahn–Seymour conjecture: an integral matching with scaled weight at least the fractional optimum?

## Question

Let $H = (V, E)$ be a finite hypergraph with nonempty hyperedges and nonnegative edge weights $w : E \to \mathbb{R}_{\ge 0}$, and let $w^*$ be the value of the optimum fractional matching (nonnegative edge values $x(e) \ge 0$ with $\sum_{e \ni v} x(e) \le 1$ for every $v \in V$, maximizing $\sum_{e \in E} w(e)\,x(e)$). Is there always an integral matching $M \subseteq E$ (a set of pairwise-disjoint hyperedges) satisfying
$$\sum_{e \in M} \left(|e| - 1 + \frac{1}{|e|}\right) w(e) \ge w^*?$$

## Known

The conjecture was posed by Zoltán Füredi, Jeff Kahn, and Paul D. Seymour ("On the fractional matching polytope of a hypergraph", *Combinatorica* 13(2):167–180, 1993, doi:10.1007/BF01303202). Nikhil Bansal and David G. Harris ("Some remarks on hypergraph matching and the Füredi–Kahn–Seymour conjecture", arXiv:2011.07097; *Random Structures & Algorithms* 62(1):52–67, 2023) restate it in this exact form in the abstract, writing verbatim: *"While the general conjecture remains open, we give several new improved bounds."* The immediately following sentence of their abstract states their main general bound: *"In particular, we show that the iterated rounding algorithm gives $\sum_{e \in M} (|e|-\delta(e))\, w(e) \ge w^*$, where $\delta(e) = |e|/(|e|^2+|e|-1)$, improving upon the baseline guarantee of $\sum_{e \in M} |e|\,w(e) \ge w^*$."*

A companion general bound with $g(e) = |e| - (|e| - 1) x(e)$ (also covering hypergraph $b$-matching, building on Brubach et al. 2020) was proved by Georg Anegg, Haris Angelidakis, and Rico Zenklusen (SOSA 2021, arXiv:2009.00697). The conjecture is proved for uniform, intersecting, constant-weight, and rank-3 hypergraphs, while general rank $\ge 4$ remains open as of December 2026. Distinct from site entry CS-F-OPT-0043 (weighted $k$-matroid intersection LP integrality gap).

## Sources

- [Some remarks on hypergraph matching and the Füredi–Kahn–Seymour conjecture (arXiv:2011.07097)](https://arxiv.org/abs/2011.07097)
- [Füredi, Kahn & Seymour, On the fractional matching polytope of a hypergraph (Combinatorica 13(2):167–180, 1993)](https://doi.org/10.1007/BF01303202)
- [Anegg, Angelidakis & Zenklusen (SOSA 2021, arXiv:2009.00697)](https://arxiv.org/abs/2009.00697)
