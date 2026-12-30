# Multiple-Linking Conway-Gordon-Sachs Conjecture for Spatial Graphs

## Question

For any finite simple graph $K$, consider piecewise-linear spatial embeddings $K \to \mathbb{R}^3$. Given any two vertex-disjoint cycles $C_1, C_2$ in $K$, their spatial images form a two-component link in $\mathbb{R}^3$ with integer linking number $\mathrm{lk}(C_1, C_2) \in \mathbb{Z}$.

Conjecture 4.5 of Alkin, Khromin, and Skopenkov (`arXiv:2608.15860v1`, Section 4):
Does every finite graph $K$ admit an embedding $K \to \mathbb{R}^3$ such that for every triple of pairwise vertex-disjoint cycles $T_1, T_2, T_3$ of length $3$ in $K$, the greatest common divisor of their three pairwise linking numbers is $1$, i.e.,
$$
\gcd\bigl(\mathrm{lk}(T_1, T_2),\, \mathrm{lk}(T_2, T_3),\, \mathrm{lk}(T_3, T_1)\bigr) = 1?
$$

## Known

- **Classical Conway–Gordon–Sachs parity invariant**: By the Conway–Gordon–Sachs theorem, every spatial embedding $K_6 \to \mathbb{R}^3$ has an odd sum of linking numbers over all unordered pairs of disjoint $3$-cycles (so in particular not all pairwise linking numbers can vanish, and $2$ cannot divide every pairwise linking number simultaneously).
- **Nikkuni's divisibility-by-3 theorem (2026)**: As recorded in Theorem 4.3 of `arXiv:2608.15860v1`, Ryo Nikkuni proved in 2026 that for *every* graph $K$ there exists an embedding $K \to \mathbb{R}^3$ such that the linking number of every pair of disjoint cycles of length $3$ is divisible by $3$ (and likewise modulo any odd integer $m$, though not modulo $2$). Assertion 4.4 further asks whether every graph $K$ admits an embedding in which all disjoint $3$-cycles have non-zero linking number.
- **Necessity of the length-3 restriction**: Alkin, Khromin, and Skopenkov remark immediately after Conjecture 4.5 that the analogue dropping the restriction "of length $3$" (allowing arbitrary pairwise disjoint cycles) is false by Negami's theorem (Ramsey-type theorems for spatial embeddings guarantee linked or knotted structures for sufficiently large complete graphs).
- **Status through December 2026**: Conjecture 4.5 of Alkin, Khromin, and Skopenkov (`arXiv:2608.15860v1`, August 2026) remains open; searches across 2025–2026 spatial graph theory literature (including Nikkuni `arXiv:2502.05930v3` and related spatial-graph linking preprints) found no resolution of the $\gcd = 1$ problem for triples of disjoint triangles.

In the primary source ([arXiv:2608.15860](https://arxiv.org/abs/2608.15860)), the authors state verbatim: "We conjecture and discuss a generalization of the Conway--Gordon--Sachs theorem to multiple linking."

## Sources

- E. Alkin, Yu. Khromin, and A. Skopenkov, *Linking invariants of spatial graphs*, [`arXiv:2608.15860v1`](https://arxiv.org/abs/2608.15860) (August 2026; Section 3, Section 4 Theorem 4.3 and Conjecture 4.5, and Section 8).
- Ryo Nikkuni, *A short proof of the generalized Conway-Gordon-Sachs theorem*, [`arXiv:2502.05930v3`](https://arxiv.org/abs/2502.05930) (June 2025).
