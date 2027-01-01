# The General Furedi-Kahn-Seymour Integrality-Gap Conjecture for Weighted Hypergraph Matching

## Question

Let $H = (V, E)$ be a finite hypergraph with non-empty edges and non-negative edge weights $w: E \to \mathbb{R}_{\ge 0}$. A fractional matching is a vector $x: E \to [0, 1]$ satisfying $\sum_{e \ni v} x(e) \le 1$ for every vertex $v \in V$, and let $w^* = \max_x \sum_{e \in E} w(e) x(e)$ denote the value of an optimal fractional matching. The Furedi-Kahn-Seymour (1993) conjecture asserts that there always exists an integral matching $M \subseteq E$ of pairwise disjoint edges such that $\sum_{e \in M} (|e| - 1 + 1/|e|) w(e) \ge w^*$. Bansal and Harris (arXiv:2011.07097v3) prove the conjecture for all rank-3 hypergraphs via iterated rounding and obtain the general bound $\sum_{e \in M} (|e| - \delta(e)) w(e) \ge w^*$ with $\delta(e) = |e| / (|e|^2 + |e| - 1)$, improving the baseline factor $|e|$ while leaving the full non-uniform conjecture open for rank $r \ge 4$. Prove or disprove the Furedi-Kahn-Seymour conjecture for arbitrary non-uniform hypergraphs of rank $r \ge 4$, and determine whether a polynomial-time rounding algorithm achieves the conjectured edge-size-dependent factor $|e| - 1 + 1/|e|$.

## Known

Weighted hypergraph matching (equivalently, weighted set packing) is a foundational LP-relaxation benchmark in combinatorial optimization and approximation algorithms. Settling the Furedi-Kahn-Seymour conjecture would establish the exact per-edge integrality-gap profile of the canonical matching polytope.

As stated in the primary source: "While the general conjecture remains open, we give several new improved bounds."

## Sources

- [Some remarks on hypergraph matching and the Füredi-Kahn-Seymour conjecture (arXiv:2011.07097)](https://arxiv.org/abs/2011.07097)
