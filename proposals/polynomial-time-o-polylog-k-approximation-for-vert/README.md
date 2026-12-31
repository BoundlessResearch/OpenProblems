# Polynomial-Time O(polylog k)-Approximation for Vertex Sparsest Cut Removing poly(log log n phi) Dependence

## Question

Can the $\mathrm{poly}(\log\log n\phi)$ factor in Theorems 1.7 and 1.8 of Anand, Lee, Li, and Saranurak (2024) for approximating Vertex Sparsest Cut ($\mathrm{VSC}$) be removed to obtain a genuine polynomial-time $O(\mathrm{polylog}\, k)$-approximation algorithm?

Given an undirected graph $G = (V, E)$ with $n = |V|$ and rational target sparsity $\phi > 0$, a vertex cut is a partition $(L, C, R)$ of $V$ with $0 < |L| \le |R|$ and no edges between $L$ and $R$; it is $\phi$-sparse if $|C| \le \phi |L \cup C|$. Letting $k$ denote the minimum separator size $|C|$ among all $\phi$-sparse vertex cuts $(L, C, R)$, can a polynomial-time algorithm either certify that no $\phi$-sparse vertex cut exists or output a valid vertex cut $(L', C', R')$ satisfying $|C'| \le O(\mathrm{polylog}\, k) \cdot \phi |L' \cup C'|$?

## Known

From the source abstract (arXiv:2403.08983):

> "We study polynomial-time approximation algorithms for (edge/vertex) Sparsest Cut and Small Set Expansion in terms of $k$, the number of edges or vertices cut in the optimal solution."


- Anand, Lee, Li, and Saranurak (STOC 2024 / arXiv:2403.08983v1, Theorems 1.7 and 1.8) obtain a polynomial-time $O(\log k \cdot \mathrm{poly}(\log\log n\phi))$-approximation (Theorem 1.7, via LP rounding) and an almost-linear time $O(\log^2 k \cdot \mathrm{poly}(\log\log n\phi))$-approximation (Theorem 1.8, via vertex cut-matching) for Vertex Sparsest Cut.
- Unlike edge cuts, where sample sets work cleanly down to $O(\log k)$ and $O(\log^2 k)$, the authors prove an unconditional barrier showing that vertex sample sets for non-balanced sparse cuts cannot avoid a $\mathrm{poly}(\log\log n\phi)$ overhead under their sample-set framework (Section 4.3 / `subsec:sample_set_lower_bound`).
- Eliminating the dependence on $n$ and $\phi$ completely to achieve a pure $O(\mathrm{polylog}\, k)$-approximation in polynomial time (or almost-linear time) remains open.

## Sources

- **Primary source:** Aditya Anand, Euiwoong Lee, Jason Li, and Thatchaphol Saranurak, *Approximating Small Sparse Cuts*, STOC 2024 / arXiv:2403.08983v1, Sections 1.1, 4.3, and 9 ([arXiv:2403.08983](https://arxiv.org/abs/2403.08983)).
