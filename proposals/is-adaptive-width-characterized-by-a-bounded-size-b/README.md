# Is adaptive width characterized by a bounded-size-bag width for high-treewidth hypergraphs?

## Question

For a hypergraph $H=(V,E)$ a fractional independent set is a weighting $w:V\to\mathbb Q_{\ge0}$ with $\sum_{v\in e}w(v)\le 1$ for every edge $e$. The adaptive width $\mathrm{adw}(H)$ is the supremum over fractional independent sets $w$ of the minimum over tree decompositions of the maximum bag weight $\sum_{v\in B}w(v)$; the $F^*_s$-width restricts the tree decompositions to bags of at most $s$ vertices. Are there computable positive integer-valued functions $g,t$, with $g(r,D)\ge r$, such that for every hypergraph $H$ with $\mathrm{tw}(H)\ge t(\mathrm{rank}(H),\Delta(H))$ the adaptive width of $H$ equals its $F^*_{g(\mathrm{rank}(H),\Delta(H))}$-width?

## Known

The problem is Open Question 2 of Matthias Lanzinger, Igor Razgon and Daniel Unterberger, "FPT Parameterisations of Fractional and Generalised Hypertree Width" (arXiv:2507.11080v4; PACMMOD 2026). The v4 conclusion is not served by the arXiv HTML reader, so the exact wording was taken from the batch manifest and could not be re-verified verbatim online; it is corroborated by the paper's Theorem 20 (for graphs of treewidth at least $4$, $\mathrm{adw}(G)$ equals the $F^*_{\Delta+1}$-width) and the stated remark that it remains open whether there is a deeper reason behind this. The paper gives FPT algorithms for generalised hypertree width, fractional hypertree width and (a discretised) adaptive width, but leaves this exact-characterization question open. Distinct from the same paper's decision-complexity question (deciding whether $\mathrm{adw}(H)\le k$ in polynomial time for fixed rational $k$). arXiv and web searches in December 2026 found no resolution.

## Sources

- [FPT Parameterisations of Fractional and Generalised Hypertree Width](https://arxiv.org/abs/2507.11080)
