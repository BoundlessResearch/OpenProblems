# Solving Directed k-Disjoint Shortest Paths with Positive Edge Weights in n^{O(k)} Time

## Question

Given a directed graph $G = (V, E)$ with strictly positive edge weights $w : E \to \mathbb{R}_{>0}$ and $k$ terminal pairs $(s_1, t_1), \dots, (s_k, t_k)$, can the Directed $k$-Disjoint Shortest Paths ($k$-DSP) problem—deciding whether there exist $k$ pairwise vertex-disjoint paths $P_1, \dots, P_k$ such that each $P_i$ is a shortest $s_i$–$t_i$ path—be solved in $n^{O(k)}$ time for every fixed $k \ge 2$?

## Known

From the source abstract (arXiv:2611.34013):

> "The $k$-Disjoint Shortest Paths problem asks for pairwise vertex-disjoint shortest paths connecting $k$ prescribed terminal pairs in a graph with positive edge weights."


- In *Directed $k$-Disjoint Shortest Paths in Polynomial Time* (`arXiv:2611.34013v1`, November 25, 2026), Yang Cao, Haoran Qi, and Hanzhi Wang give the first polynomial-time algorithm for Directed $k$-DSP with positive weights for every fixed $k$, running in $n^{g(k)}$ time with doubly exponential dependence $g(k) = O\bigl(k^{(k+1)2^{k-1}}\bigr)$, and ask in Question 11.1 (`11_open_problems.tex` L7) whether the runtime can be improved to $n^{k^{O(1)}}$ or even $n^{O(k)}$.
- On November 26, 2026, two independent follow-ups settled the first part ($n^{k^{O(1)}}$): Saeed Amiri (`arXiv:2611.36595v1`) gave an $O(m + n\log n) + f(k)n^{6k^2 - 4k - 1}$ algorithm (explicitly noting that it answers the first part of Question 11.1), and William Lochet, M. S. Ramanujan, and Saket Saurabh (`arXiv:2611.36548v1`) gave an $n^{O(k^2)}$ algorithm via guillotine cuts and sketched an $n^{O(k \log k)}$ bound in Section 4.
- As Amiri explicitly notes (`arXiv:2611.36595v1`, Section 7, "The exponent"), improving the exponent down to $O(k)$—achieving an $n^{O(k)}$-time algorithm, matching the known $W[1]$-hardness lower bound of $n^{\Omega(k)}$ on DAGs and undirected graphs (see e.g. Lochet `arXiv:1912.10486v2` and Bentert et al. `arXiv:2007.12502v2`, while $2$-DSP was sped up to linear/near-linear time in `arXiv:2404.15916v2` and `arXiv:2611.02154v1`)—remains open.

## Sources

- Yang Cao, Haoran Qi, and Hanzhi Wang (2026), *Directed $k$-Disjoint Shortest Paths in Polynomial Time* ([arXiv:2611.34013v1](https://arxiv.org/abs/2611.34013)), Section 11, Question 11.1.
- Saeed Amiri (2026), *Directed $k$ Disjoint Shortest Paths Is Polynomial for Every Fixed $k$* ([arXiv:2611.36595v1](https://arxiv.org/abs/2611.36595)), Section 7.
- William Lochet, M. S. Ramanujan, and Saket Saurabh (2026), *Directed disjoint shortest paths via guillotine cuts* ([arXiv:2611.36548v1](https://arxiv.org/abs/2611.36548)), Section 4.
