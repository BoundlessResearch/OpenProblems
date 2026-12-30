# Is adaptive width characterized by a minimum-weight-threshold width $\mathcal{F}^*_\delta$ for high-treewidth hypergraphs?

## Question

For a hypergraph $H=(V,E)$ (with nonempty hyperedges and no isolated vertices, following Section 2 of the source paper), a fractional independent set is a weighting $w:V\to\mathbb Q_{\ge0}$ with $\sum_{v\in e}w(v)\le 1$ for every edge $e\in E$. The adaptive width $\mathrm{adw}(H)$ is the supremum over fractional independent sets $w$ of the minimum over tree decompositions of the maximum bag weight $\sum_{v\in B}w(v)$. For a positive integer $\delta\ge\mathrm{rank}(H)$, $\mathcal{F}^*_\delta$ denotes the subfamily of fractional independent sets whose nonzero vertex weights are all at least $1/\delta$ (i.e., $w(v)=0$ or $w(v)\ge 1/\delta$ for every $v\in V$), and the $\mathcal{F}^*_\delta$-width is the corresponding supremum restricted to $w\in\mathcal{F}^*_\delta$. Are there computable positive integer-valued functions $g,t$, with $g(r,D)\ge r$, such that for every hypergraph $H$ with $\mathrm{tw}(H)\ge t(\mathrm{rank}(H),\Delta(H))$, the adaptive width of $H$ equals its $\mathcal{F}^*_{g(\mathrm{rank}(H),\Delta(H))}$-width?

## Known

The problem is Open Question 2 in Section 6 (p. 41) of Matthias Lanzinger, Igor Razgon, and Daniel Unterberger, "FPT Parameterisations of Fractional and Generalised Hypertree Width" (arXiv:2507.11080v4, 3 December 2026; extending the PODS 2026 / PACMMOD 4(2) conference version arXiv:2507.11080v3, DOI https://doi.org/10.1145/3801900), stated verbatim as: "Are there computable positive integer-valued functions $g, t$, with $g(r, D) \ge r$, such that the following holds? Let $H$ be a hypergraph with $\mathrm{tw}(H) \ge t(\mathrm{rank}(H), \Delta(H))$. Then the adaptive width of $H$ is its $\mathcal{F}^*_{g(\mathrm{rank}(H),\Delta(H))}$-width." In Section 3.4 (Definition 20 and Theorem 24 of v4), the authors prove the rank-2 case: for every simple graph $G$ with $\mathrm{tw}(G)\ge 4$, $\mathrm{adw}(G)=\mathcal{F}^*_{\Delta(G)+1}\text{-width}(G)$, which together with their FPT approximation scheme for $\mathcal{F}^*_\delta$-width yields an FPT approximation scheme for adaptive width on such graphs. Extending Theorem 24 to hypergraphs of rank greater than 2 remains open. Distinct from the same paper's decision-complexity question (deciding whether $\mathrm{adw}(H)\le k$ in polynomial time for fixed rational $k$, open PR #1713) and from CS-E-DB-0101. arXiv and web searches in December 2026 found no resolution.

## Sources

- [FPT Parameterisations of Fractional and Generalised Hypertree Width](https://arxiv.org/abs/2507.11080)
- [FPT Parameterisations of Fractional and Generalised Hypertree Width (PACMMOD 4(2), PODS 2026)](https://doi.org/10.1145/3801900)
