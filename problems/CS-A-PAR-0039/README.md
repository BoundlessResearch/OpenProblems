# Worst-Case Near-Linear Batch Work and Adaptive-Adversary Parallel Batch-Dynamic Graph Spanners and Spectral Sparsifiers

## Question

Let $G = (V, E)$ be an $n$-vertex undirected graph undergoing batches $B_1, B_2, \dots$ of edge insertions and deletions in the parallel batch-dynamic PRAM/work-depth model. Ghaffari and Koo (arXiv:2507.06338v1, SPAA 2025) give the first parallel batch-dynamic algorithms maintaining $(2k-1)$-spanners with $\tilde{O}(n^{1+1/k})$ edges, sparse $O(n)$-edge $\tilde{O}(\log n)$-stretch spanners, and $\tilde{O}(n)$-edge $(1 \pm \epsilon)$-cut and spectral sparsifiers (via $t$-bundles of spanners) with $\mathrm{poly}(\log n)$ depth and amortized work $\tilde{O}(|B_i|)$ per batch against an oblivious adversary. Two fundamental open problems remain beyond this breakthrough: (1) de-amortization -- determine whether a parallel batch-dynamic algorithm can maintain a $(2k-1)$-spanner with $\tilde{O}(n^{1+1/k})$ edges (or a $(1 \pm \epsilon)$-spectral sparsifier with $\tilde{O}(n/\epsilon^2)$ edges) in $\mathrm{poly}(\log n)$ depth and worst-case work $\tilde{O}(|B_i|)$ per batch $B_i$, and (2) adaptive adversary -- determine whether the same near-linear batch work and $\mathrm{poly}(\log n)$ depth can be achieved against an adaptive adversary whose update batches depend on the maintained spanner or sparsifier edges, or prove a polynomial work-depth-stretch lower bound separating worst-case or adaptive parallel batch-dynamic maintenance from the amortized oblivious regime.

## Known

Parallel batch-dynamic graph spanners and spectral sparsifiers are core subroutines for scalable dynamic Laplacian solvers, shortest-path oracles, and streaming graph analytics on multicore architectures. Ghaffari and Koo (arXiv:2507.06338v1, SPAA 2025) resolve amortized near-linear batch work at polylogarithmic depth against an oblivious adversary, leaving worst-case batch work and adaptive-adversary robustness open.

## Sources

- [Parallel Batch-Dynamic Algorithms for Spanners, and Extensions (arXiv:2507.06338)](https://arxiv.org/abs/2507.06338)
