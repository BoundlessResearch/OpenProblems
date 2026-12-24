# The Nelson–Nguyen conjecture: is a column-sparse SparseStack random matrix with $\zeta=O((\log r)/\varepsilon)$ and $k=O(r/\varepsilon^2)$ an oblivious $(1\pm\varepsilon)$ subspace embedding?

## Question

A SparseStack (OSNAP-style) sketch is a random matrix $\Omega\in\mathbb{R}^{k\times n}$ in which each column has exactly $\zeta$ nonzero entries, each $\pm1/\sqrt{\zeta}$. Is it true that there are absolute constants $C_1,C_2>0$ such that for every $n$, every $r\le n$ and every $\varepsilon\in(0,1/2)$ there is such a distribution with $\zeta\le C_1(\log r)/\varepsilon$ and $k\le C_2 r/\varepsilon^2$ that is an oblivious subspace embedding with distortion $\alpha=1-\varepsilon$, $\beta=1+\varepsilon$, i.e. for every fixed $r$-dimensional subspace, with probability $\ge 2/3$ it preserves all norms in that subspace up to $(1\pm\varepsilon)$ simultaneously?

## Known

Nelson and Nguyen introduced sparse oblivious subspace embeddings (OSNAP) in 2013 and conjectured the simultaneous optimal scaling $\zeta=O((\log r)/\varepsilon)$, $k=O(r/\varepsilon^2)$. Cohen (2016) proved $\zeta=O((\log r)/\varepsilon)$ suffices but only with a suboptimal $k=O((r\log r)/\varepsilon^2)$, while the optimal $k=O(r/\varepsilon^2)$ is currently attainable only with $\zeta=O((\log^2 r)/\varepsilon)$ or larger; no construction is known meeting both bounds at once. The Simons workshop report (arXiv:2602.05394v3, updated 20 Aug 2026, Problem 5.4) states that the conjecture "remains open, though we are painfully close to resolving it". Recent claims are tracked under literature: Tropp (arXiv:2603.04365) proves the one-sided injectivity (lower-distortion / OSI) at the conjectured scaling for a complex SparseStack variant, with the upper-distortion bound still open; a non-peer-reviewed GitHub "Sparse-Fock" preprint claims the full affirmative. A December 2026 search of arXiv and the web found no accepted resolution. Related site entry: CS-E-DM-0018 (fast application time of a Johnson–Lindenstrauss map, a different question about the same sparse sketches).

## Sources

- [Linear Systems and Eigenvalue Problems: Open Questions from a Simons Workshop](https://arxiv.org/abs/2602.05394)
