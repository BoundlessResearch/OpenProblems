# Competitive-Ratio and I/O-Amplification Bounds for Kernel-Managed Expert-Cache Tiering Under Non-Stationary MoE Routing

## Question

Si, Lin, Li, and Zhang (arXiv:2608.12103v2, Aug 2026) evaluate OS kernel page-cache tiering against user-space oracle static pinning for trillion-parameter Mixture-of-Experts (MoE) inference (128-896 experts per layer, 1.45 TB expert pool on GH200), observing that kernel recency matches oracle static frequency while remaining robust under domain shift, whereas MGLRU paired with balloon-style locked memory causes ~2x reclaim-driven device traffic amplification, and imperfect one-layer router lookahead (64.7% recall) yields only 0.3% median latency gain vs. 5.0% for perfect lookahead. Establish an online-paging and OS-reclaim theory for multi-layer MoE expert tiering with DRAM budget $C < E$ (total experts $E$) and noisy $h$-layer router predictions of recall $r \in [0, 1]$: (1) prove tight competitive-ratio bounds comparing recency-based kernel eviction (MGLRU) plus prediction-guided admission against offline optimal and static-frequency oracles under non-stationary domain-shift regimes; and (2) characterize the exact lookahead-recall threshold $r^*(C/E, h)$ above which asynchronous kernel readahead provably reduces end-to-end decode latency without inducing reclaim thrashing.

## Known

Trillion-parameter sparse MoE models are increasingly deployed for scientific discovery on memory-constrained nodes; rigorous paging and reclaim bounds prevent I/O amplification cliffs in OS-managed weight tiering.

## Sources

- [Who Should Own the Expert Cache? Kernel-Managed Tiering for Trillion-Parameter MoE Inference (arXiv:2608.12103)](https://arxiv.org/abs/2608.12103)
