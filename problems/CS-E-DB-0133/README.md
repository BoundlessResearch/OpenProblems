# Is the maximal-clique recovery threshold optimal for the highest-degree hyperedges of a heterogeneous random hypergraph projection?

## Question

Fix integers $2\le d_1<\dots<d_k$ and reals $0<\delta_j<1$. In the heterogeneous random hypergraph on vertex set $[n]$, each possible hyperedge of degree $d_j$ is included independently with probability $p_j=n^{1-d_j+\delta_j+o(1)}$. One observes only the graph projection (2-section), in which two distinct vertices are adjacent exactly when they co-occur in at least one hyperedge, and attempts to recover the hyperedges of the largest degree $d_k$ by listing the maximal cliques of size $d_k$ in the projection. Morgan and Guo prove (Theorem 1.1) that almost-exact recovery of the degree-$d_j$ hyperedges ($d_j\ge3$, in expected symmetric difference $\mathbb{E}[|\mathcal{H}_j \triangle \widehat{\mathcal{H}}_j|] = o(1)\mathbb{E}[|\mathcal{H}_j|]$) succeeds when $\delta^*:=\max_i\delta_i<\frac{d_j-2}{d_j}+\frac{2\delta_j}{d_j(d_j-1)}$ (reducing to $\delta<\frac{d-1}{d+1}$ in the $d$-uniform case $d_j=d$, $\delta^*=\delta_j=\delta$). Is this threshold optimal for the highest-degree hyperedges: does almost-exact recovery of the degree-$d_k$ hyperedges become impossible once $\delta^*$ exceeds the stated bound, so that the achievability threshold is sharp?

## Known

Alexander Morgan and Chenghao Guo ("Achievability of Heterogeneous Hypergraph Recovery from its Graph Projection", arXiv:2603.01268, March 2026) define the heterogeneous random hypergraph model and prove the achievability result above: maximal-clique selection achieves almost-exact recovery of the degree-$d_j$ hyperedges below the stated density threshold, generalizing a known threshold for recovering $d$-uniform hypergraphs from noiseless (Bresler–Guo–Polyanskiy COLT 2024; Bresler–Guo–Polyanskiy–Yao arXiv:2502.14988) and noisy projections (Gong–Li–Xu arXiv:2506.17527, ISIT 2026 / v4 Dec 2026, settling the $k=2, d_1=2, d_2=d$ case). They prove only achievability; the paper states no matching converse and lists the impossibility direction as open, writing verbatim: "We conjecture the threshold to be optimal for recovering hyperedges with the largest degree." The question is whether this threshold is sharp -- whether a matching impossibility result holds above the threshold for the highest-degree ($d_k$) hyperedges. arXiv and web searches in December 2026 found no resolution.

## Sources

- [Achievability of Heterogeneous Hypergraph Recovery from its Graph Projection](https://arxiv.org/abs/2603.01268)
