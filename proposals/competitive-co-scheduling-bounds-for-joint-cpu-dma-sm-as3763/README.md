# Competitive Co-Scheduling Bounds for Joint CPU-DMA-SM KV-Cache Restoration Under Tight TTFT Tail-Latency Constraints in LLM Serving

## Question

Motivated by Perry (Choi et al., arXiv:2612.29939v1, Dec 2026), which reveals that overlapping host-to-GPU KV-cache restoration with LLM inference suffers up to 24x mean time-to-first-token (TTFT) inflation from three coupled bottlenecks (CPU copy-submission overhead, DMA head-of-line blocking, and streaming multiprocessor contention) and reduces mean TTFT by 15-96 percent while reaching 95 percent of PCIe bandwidth by isolating latency-critical input transfers and aggregating bulk KV copies into coalesced DMA transfers with GPU-local scatter, formulate and solve the online three-resource co-scheduling problem. Given an arrival stream of variable-length prefill/decode requests sharing a CPU submission queue with per-call overhead $\tau_c$, a non-preemptive PCIe DMA channel of bandwidth $B$ with coalescing granularity $g$, and $M$ GPU streaming multiprocessors split between attention compute and scatter kernels, derive tight competitive-ratio and Pareto-frontier bounds trading off p99 TTFT against sustained token throughput, and determine whether a constant-competitive online preemptive-coalescing scheduler exists without clairvoyant knowledge of output decode lengths.

## Known

Rigorous co-scheduling guarantees across CPU, PCIe DMA, and GPU SMs establish fundamental throughput-latency limits for memory-tiered long-context LLM serving clusters.

## Sources

- [Reducing KV Cache Restoration Stalls in LLM Serving (arXiv:2612.29939)](https://arxiv.org/abs/2612.29939)
