# Tight Space-Query-Approximation Lower Bounds for Dynamic Turnstile ANN and Sliding-Window Kernel Density Sketches

## Question

Danait, Das, and Bhore (arXiv:2510.23039v2, Sep 2026) construct sublinear-space sketches achieving $O(n^{(1 - \eta)(1 + \rho)})$ memory for dynamic/turnstile Approximate Nearest Neighbor (ANN) search (with LSH exponent $\rho$ and $0 < \eta < 1$) and $O(LW (\sqrt{1 + \varepsilon} - 1)^{-1} \log^2 N)$ memory for Sliding-Window Approximate Kernel Density Estimation (A-KDE) over window size $N$ and error $\varepsilon$. Establish matching information-theoretic lower bounds or tighter sketches for both streaming regimes: (1) prove whether the exponent $(1 - \eta)(1 + \rho)$ is optimal for turnstile $c$-ANN under worst-case deletions and adaptive queries (or break it via data-dependent hashing); and (2) determine the exact minimax dependence on $\varepsilon^{-1}$, window size $N$, and kernel minimum density $\mu$ for sliding-window A-KDE, specifically whether the $\log^2 N$ factor can be reduced to $O(\log N)$.

## Known

Sublinear ANN and kernel density sketches underpin real-time scientific sensor streams, genomics indexing, and vector-database retrieval where tight space-error trade-offs govern memory feasibility.

## Sources

- [Sublinear Sketches for Approximate Nearest Neighbor and Kernel Density Estimation (arXiv:2510.23039)](https://arxiv.org/abs/2510.23039)
