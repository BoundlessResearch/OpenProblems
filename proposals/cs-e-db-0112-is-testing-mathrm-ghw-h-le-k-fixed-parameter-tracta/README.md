# Is testing $\mathrm{ghw}(H)\le k$ fixed-parameter tractable when parameterised by $k$ and the rank of $H$?

## Question

For a hypergraph $H$, a tree decomposition $(T,(B_t))$ has bags covering every hyperedge and, for each vertex, a connected set of bags containing it; its width is $\max_t\rho_H(B_t)$, where $\rho_H(B)$ is the least number of hyperedges covering $B$, and $\mathrm{ghw}(H)$ is the least width. With $\mathrm{rank}(H)$ the maximum hyperedge size: is there an algorithm deciding $\mathrm{ghw}(H)\le k$ in time $f(k,\mathrm{rank}(H))\cdot|H|^{O(1)}$ for a computable $f$?

## Known

Lanzinger, Razgon and Unterberger (FPT Parameterisations of Fractional and Generalised Hypertree Width, arXiv:2507.11080v4, PACMMOD 2026) give the first exact FPT algorithms for $\mathrm{ghw}$ and $\mathrm{fhw}$, parameterised by $k$, $\mathrm{rank}(H)$ and the maximum degree $\Delta(H)$; Section 6: "the open question is as follows: is testing ghw(H) <= k fixed-parameter tractable if parameterised by k and rank(H)?" Parameterised by $k$ alone the problem is paraNP-hard (Gottlob et al.), and under bounded intersection it is in XP (Gottlob et al.). FPT approximations: Razgon (arXiv:2212.13423, bounded rank) and Lanzinger–Razgon (arXiv:2309.17049, bounded intersection). arXiv and web searches in December 2026 found no resolution. Related entry: recognition of $\mathrm{sc\text{-}fhw}(H)\le k$ (CS-E-DB-0101).

## Sources

- [FPT Parameterisations of Fractional and Generalised Hypertree Width](https://arxiv.org/abs/2507.11080)
- [Constant ratio FPT approximation of hypertree width parameters for hypergraphs of bounded rank](https://arxiv.org/abs/2212.13423)
- [FPT Approximation of Generalised Hypertree Width for Bounded Intersection Hypergraphs](https://arxiv.org/abs/2309.17049)
