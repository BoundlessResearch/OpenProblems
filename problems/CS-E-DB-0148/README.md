# For fixed rational $k$, can one decide in polynomial time whether a hypergraph has adaptive width at most $k$?

## Question

For a hypergraph $H=(V,E)$, a fractional independent weighting is a map $w:V\to\mathbb R_{\ge0}$ with $\sum_{v\in e}w(v)\le1$ for every $e\in E$. Following the convention of Section 2 of the source paper, $H=(V,E)$ is assumed to have nonempty hyperedges and no isolated vertices (every vertex lies in at least one hyperedge). The adaptive width (Marx 2011) is $\mathrm{adw}(H)=\sup_w\min_{(T,\chi)}\max_{t\in V(T)}\sum_{v\in\chi(t)}w(v)$, with the minimum over tree decompositions $(T,\chi)$ of $H$. What is the complexity of deciding $\mathrm{adw}(H)\le k$? This record asks the following: is there, for every fixed rational $k>0$, a polynomial-time algorithm that, given $H$, decides whether $\mathrm{adw}(H)\le k$?

## Known

Lanzinger, Razgon and Unterberger (arXiv:2507.11080v4, Section 3.4): "Nonetheless, the complexity of deciding adaptive width exactly remains an open problem. The best (and to our knowledge only non-trivial) known algorithms so far express the problem as a double-exponential size linear program" (Abo Khamis et al., 2025). They give FPT algorithms for discretised variants and, on graphs of treewidth at least 4, an FPT $(1+\varepsilon)$-approximation of adaptive width parameterised by width, maximum degree and $\varepsilon$. Adaptive width lies between submodular width and fractional hypertree width and was introduced by Marx in his study of tractable constraint satisfaction. The source asks for the exact complexity, which is not a yes/no question. This record states one direction of it, membership in P for every fixed rational $k$. An NP-hardness proof for some fixed $k$ would refute it only under $\mathrm{P}\ne\mathrm{NP}$. Nearest site entries: CS-E-DB-0101. arXiv and web searches in December 2026 found no resolution.

## Sources

- [FPT Parameterisations of Fractional and Generalised Hypertree Width](https://arxiv.org/abs/2507.11080)
