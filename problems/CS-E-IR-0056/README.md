# Selectivity-Adaptive Space-Time-Recall Lower Bounds and Navigability Thresholds for Graph-Based Filtered Approximate Nearest Neighbor Search

## Question

1. **Selectivity-Adaptive Space-Time-Recall Lower Bounds**: Let $X \subset \mathbb{R}^d$ be a database of $n$ vectors equipped with structured attributes from a predicate family $\mathcal{P}$, queried by $(q, \phi)$ with predicate selectivity $s = |X_\phi|/n \in [s_{\min}, 1]$. Establish tight space-query-time lower bounds (in the cell-probe or proximity-graph navigation model) for a single unified index guaranteeing $(1+\varepsilon)$-approximate nearest neighbor recall at least $1-\delta$ uniformly over all $s \in [s_{\min}, 1]$, determining whether any index with $O(n\,\mathrm{polylog}\,n)$ space can simultaneously match pre-filtering at ultra-low selectivity and unfiltered graph search at high selectivity.
2. **Critical Subgraph Navigability and Edge-Augmentation Thresholds**: For navigable proximity graphs (such as HNSW or Vamana) with maximum out-degree $\Delta$ queried via in-graph predicate filtering, characterize the sharp critical selectivity threshold $s_c(d, \Delta)$ below which the attribute-induced subgraph $G[X_\phi]$ loses giant-component navigability or incurs $\Omega(n^\gamma)$ greedy-search hop blowup under correlated attribute-vector distributions, and determine the minimum attribute-aware edge augmentation budget required to restore $O(\mathrm{polylog}\,n)$ search hops.

## Known

Modern vector databases and retrieval-augmented generation (RAG) systems execute *Filtering Approximate Nearest Neighbor (Filtering ANN)* queries that combine high-dimensional vector similarity with structured attribute predicates whose selectivity $s = |X_\phi| / n$ spans orders of magnitude ($0.1\%$ to $100\%$). In `arXiv:2508.16263v2` (SIGMOD 2026), Li et al. benchmark 10 Filtering ANN algorithms across 4 datasets of up to $10^7$ vectors and show empirically that no existing pre-filtering, post-filtering, or in-graph filtering design dominates across the full selectivity spectrum due to pruning overhead, entry-point mismatch, and disconnected filtered subgraphs.

This unified experimental study highlights two fundamental open theoretical questions in information retrieval indexing (formulated as Question 1 and Question 2 above).

## Sources

- [Attribute Filtering in Approximate Nearest Neighbor Search: An In-depth Experimental Study (arXiv:2508.16263)](https://arxiv.org/abs/2508.16263)
