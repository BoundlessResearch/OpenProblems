# What is the optimal universal entanglement bound for gapped fully connected $O(n^{-\kappa})$ Hamiltonians when $1/2<\kappa<1$?

## Question

Consider $n$-qubit Hamiltonians $H=\sum_i h_i+\sum_{i<j}h_{ij}$ with bounded on-site terms $\lVert h_i\rVert\le c_1$ and all-to-all pairwise interactions $\lVert h_{ij}\rVert\le c_2\,n^{-\kappa}$, having a nondegenerate ground state with spectral gap at least $\Delta>0$. For $1/2<\kappa<1$, is $O(n^{2-2\kappa}\log n)$ a universal upper bound on the von Neumann entanglement entropy $S(\rho_A)$ of every bipartition $A$, across all such Hamiltonians (uniformly in $n$)?

## Known

Kim and Kuwahara (Tunable Ground-State Entanglement in Fully Connected Quantum Systems, arXiv:2611.26430v1, 19 Nov 2026, quant-ph), Section VI (Discussion), construct a specific Fourier-paired gapped model realising $\Theta(n^{2-2\kappa}\log n)$ entanglement (with a size-independent gap for $3/4\le\kappa\le1$), while the best general upper bound they can prove is the weaker $O(n^{3-3\kappa}\log n)$. They state that the optimal universal entanglement upper bound for nondegenerate uniformly gapped fully connected Hamiltonians with bounded on-site terms and pairwise interactions of strength $O(n^{-\kappa})$ remains unknown for $1/2<\kappa<1$. The bound is sub-volume for $\kappa>1/2$. This concerns fully connected (non-geometric) systems and is distinct from the two-dimensional lattice area-law conjecture (CS-F-QC-0051). arXiv searches in December 2026 found no resolution.

In the primary source ([arXiv:2611.26430](https://arxiv.org/abs/2611.26430)), the authors state verbatim: "We further show that the ground state is unique and separated from the rest of the spectrum by a system-size-independent gap for $3/4 \leq \kappa \leq 1$, while weak-coupling analysis and numerical calculations suggest that the gap remains open also for $1/2 \leq \kappa < 3/4$."

## Sources

- [Tunable Ground-State Entanglement in Fully Connected Quantum Systems: From Logarithmic to Volume-Law Scaling](https://arxiv.org/abs/2611.26430)
