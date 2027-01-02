# Communication-Memory Pareto Bounds and Competitive Cache Balancing for Distributed Sparse Attention on Multi-Chiplet Accelerators

## Question

L2C2 (Bai, Mu, Zhou, and Jia, arXiv:2611.33691v2, ICCAD 2026) accelerates long-context agent LLM inference with sparse attention (SpAt) across distributed chiplets by combining Split-Comm Attention and Ring Attention during incremental prefill and using interleaved token assignment plus dynamic cache balancing during decoding (achieving 1.45x and 1.53x speedups). Establish a formal architectural theory for distributed sparse attention on a $P$-chiplet system with per-chiplet SRAM capacity $M$, HBM bandwidth $B_{\mathrm{mem}}$, and die-to-die interconnect bandwidth $B_{\mathrm{net}}$ over sequence length $L$ with sparsity budget $k \ll L$: (1) derive tight latency lower bounds characterizing the exact Pareto frontier between HBM traffic and inter-chiplet communication as a function of $(P, M, L, k, B_{\mathrm{mem}}, B_{\mathrm{net}})$ and identify the optimal switching threshold between Split-Comm and Ring schedules; and (2) prove tight competitive-ratio bounds for online dynamic KV-cache rebalancing under adversarial or Zipf-skewed sparse attention patterns.

## Known

Multi-chiplet wafer-scale accelerators power long-context scientific reasoning agents and genomic/materials foundation models; tight communication-memory frontiers guide hardware-software co-design beyond empirical heuristics.

## Sources

- [L2C2: Enhancing Large-scale Chiplets for Agent Long-Context LLM Inference with Sparse and Distributed Attention (arXiv:2611.33691)](https://arxiv.org/abs/2611.33691)
