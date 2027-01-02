# Eliminating Polylogarithmic Overhead in Rank-Parameterized Linear Programming via O(sqrt(n) log(mU/eps)) Linear System Solves

## Question

For a linear program $\min\{c^\top x : A^\top x = b,\; l \le x \le u\}$ over $x \in \mathbb{R}^m$ with $A \in \mathbb{R}^{m \times n}$ of rank $n$ and input/initial-point magnitude bound $U$, Lee and Sidford achieved $\epsilon$-accuracy in $O(\sqrt{n} \log^{13} m \cdot \log(mU/\epsilon))$ solves of positive-diagonal linear systems $A^\top \mathbf{D} A$, and Song (arXiv:2609.30853v1, Sep 2026) reduces this by $\log^9 m$ to $O(\sqrt{n} \log^4 m \cdot \log(mU/\epsilon))$ solves given an interior point and finite certified bound $U$. Prove or disprove Song's conjecture: construct an interior-point algorithm solving general rank-$n$ linear programs to additive accuracy $\epsilon \in (0, 1)$ using only $O(\sqrt{n} \log(mU/\epsilon))$ solves of linear systems in $A^\top \mathbf{D} A$ (removing all extra $\mathrm{polylog}(m)$ factors), or prove a super-logarithmic query/iteration lower bound ruling out $O(\sqrt{n} \log(mU/\epsilon))$.

## Known

Rank-parameterized linear programming is a cornerstone of convex optimization, large-scale scientific resource allocation, and optimal-transport / neural-network verification solvers where the constraint count $m$ vastly exceeds the rank $n$.

As stated in the primary source: "We conjecture that O(\sqrt n\log(mU/\epsilon)) such linear-system solves suffice."

## Sources

- [Faster Linear Programming with $\sqrt{\mathrm{rank}}$ Linear System Solves (arXiv:2609.30853)](https://arxiv.org/abs/2609.30853)
