# Optimal Cache-Line Granularity Scheduling and Bandwidth-Latency Tradeoffs for CXL-Disaggregated Sparse Attention KV Caches

## Question

Consider a disaggregated large-language-model serving cluster in which prefill and decode nodes share a remote Compute Express Link (CXL) memory pool supporting cache-line granularity load/store access of size $B$ bytes (e.g., $B = 64$), alongside a coarse-grained RDMA interconnect. For a sparse-attention transformer with context length $L$, hidden head dimension $d$, and per-step top-$k$ key-value (KV) selection ($k \ll L$), Ma et al. (arXiv:2606.19746v1, SAC) demonstrate empirically that on-demand CXL cache-line fetching of only selected KV entries outperforms full-prefix RDMA KV transfers by up to 2.1x in throughput, 9.7x in time-to-first-token (TTFT), and 1.8x in time-between-tokens (TBT). However, no closed-form queueing-theoretic or scheduling characterization determines the exact sparsity threshold $k/L$, batch size $b$, and CXL-to-HBM bandwidth ratio $\rho$ at which fine-grained CXL demand-fetching dominates bulk RDMA prefetching under tail-latency SLOs. Formulate a unified analytical model of CXL cache-line memory-pool contention and multi-tenant sparse-attention decode batching, prove the exact Pareto frontier between TTFT, TBT, and memory-pool utilization as a function of $(L, k, b, B, \rho)$, and design a provably competitive online KV placement and prefetching policy that achieves optimal throughput under dynamic sparsity patterns.

## Known

As long-context sparse-attention LLMs scale to million-token contexts, KV-cache memory capacity and interconnect amplification dominate inference cost. Grounded in SAC (arXiv:2606.19746v1), this problem seeks rigorous systems-level optimality bounds and online scheduling guarantees for CXL-disaggregated sparse KV memory pools.

## Sources

- [SAC: Disaggregated KV Cache System for Sparse Attention LLMs with CXL (arXiv:2606.19746)](https://arxiv.org/abs/2606.19746)
