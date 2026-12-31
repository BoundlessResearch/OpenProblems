# Non-Adaptive Subquadratic-Query Stochastic Maximal Matching on General Graphs

## Question

Given a general (not necessarily bipartite) simple $n$-vertex graph $G = (V, E)$ in which each edge independently appears in the realized subgraph $G_p \subseteq G$ with fixed probability $p \in (0, 1]$, does there exist a non-adaptive randomized algorithm making $o(n^2)$ edge queries $Q \subseteq E$ up front such that, with high probability ($1 - 1/n$), the realized queried subgraph $Q_p = Q \cap G_p$ contains a matching $M \subseteq Q_p$ that is maximal in $G_p$?

## Known

From the source abstract (arXiv:2612.09257):

> "We study $\textit{maximal}$ matchings in the well-established $\textit{stochastic setting}$ of Blum et al."


- Behnezhad, Blum, and Derakhshan (SODA 2022) posed whether any non-adaptive algorithm can compute a maximal matching in the stochastic matching model using subquadratic $o(n^2)$ queries (whereas computing a $(1-\epsilon)$-approximate maximum matching takes only $O_{\epsilon, p}(n)$ non-adaptive queries).
- Azarmehr, Blum, and Vakilian (`arXiv:2612.09257v1`, December 2026) resolved this open problem in the affirmative for **bipartite** graphs, giving a polynomial-time non-adaptive algorithm making $\widetilde{O}(n^{1.5}/\sqrt{p})$ queries (and a computationally unbounded algorithm making $O(n\log^2 n / p)$ queries, nearly matching the $\Omega(n\log n / p)$ lower bound).
- For **general (non-bipartite)** graphs, their bipartite edge-degree-constrained subgraph (EDCS) / Hall-witness survival analysis does not apply, and whether a non-adaptive $o(n^2)$-query algorithm exists remains open (`arXiv:2612.09257v1`, Abstract and Section 1; other 2026 stochastic-matching papers such as `arXiv:2605.14195v1` and `arXiv:2611.03367v1` study $(1-\epsilon)$-approximate maximum matching rather than maximal matching).

## Sources

- Amir Azarmehr, Avrim Blum, and Ali Vakilian (2026), *Stochastic Matchings and Maximality* ([arXiv:2612.09257v1](https://arxiv.org/abs/2612.09257)), Abstract and Section 1.
- Soheil Behnezhad, Avrim Blum, and Mahsa Derakhshan (2022), *Stochastic Vertex Cover with Few Queries*, Proceedings of SODA 2022, pp. 1808–1846 ([arXiv:2112.05415](https://arxiv.org/abs/2112.05415)).
