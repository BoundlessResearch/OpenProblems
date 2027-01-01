# High-Dimensional Euclidean Trade-Offs and Dynamic Worst-Case Complexity of Proximity Graphs for Approximate Nearest Neighbor Search

## Question

Consider proximity-graph indices (such as HNSW, Vamana, and navigable small-world graphs) for $(1+\epsilon)$-approximate nearest neighbor (ANN) search over $n$ points with aspect ratio $\Delta$ in a metric space of doubling dimension $\lambda$ or in high-dimensional Euclidean space $\mathbb{R}^d$. Lu and Tao (arXiv:2509.07732v1) construct a $(1+\epsilon)$-ANN proximity graph in near-linear time with $O((1/\epsilon)^\lambda n \log \Delta)$ edges and $(1/\epsilon)^\lambda \mathrm{polylog}(\Delta)$ query time for constant $\lambda = O(1)$, prove a worst-case $\Omega((1/\epsilon)^\lambda n + n \log \Delta)$ edge lower bound on general doubling metrics, and use Euclidean geometry to eliminate the $\log \Delta$ edge factor down to $O((1/\epsilon)^\lambda n)$. Two fundamental regimes remain unresolved: (1) in the high-dimensional Euclidean regime $d = \omega(\log \log n)$ (where $\lambda = \Theta(d)$ makes $(1/\epsilon)^\lambda$ vacuous), characterize the tight worst-case trade-off between graph edge count $m(n, d, \epsilon)$ and greedy-routing query complexity $q(n, d, \epsilon)$, determining whether proximity graphs can match or beat locality-sensitive hashing (LSH) exponents without distributional assumptions; and (2) under dynamic point insertions and deletions, determine whether a proximity graph can maintain $O((1/\epsilon)^\lambda n)$ space and polylogarithmic worst-case query time with sublinear amortized update cost.

## Known

Proximity graphs power modern vector databases and retrieval-augmented generation (RAG) engines for scientific literature and molecular embedding search, yet their worst-case high-dimensional and dynamic theoretical guarantees lag far behind practice. Lu and Tao (arXiv:2509.07732v1, Sep 2025) settle low-doubling-dimension static construction and Euclidean separation, leaving high-dimensional Euclidean trade-offs and dynamic worst-case bounds open.

## Sources

- [Proximity Graphs for Similarity Search: Fast Construction, Lower Bounds, and Euclidean Separation (arXiv:2509.07732)](https://arxiv.org/abs/2509.07732)
