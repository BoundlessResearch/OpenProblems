# Competitive Bounds for Reuse-Aware Placement and Stable Page Scanning in Driver-Layer GPU Memory Deduplication

## Question

Motivated by gKSM (Gao et al., SIGOPS ATC 2026, arXiv:2610.25219v1), which eliminates duplicate model-weight and runtime pages across co-located serverless LLM instances via GPU-offloaded hashing, CUDA Virtual Memory Management (VMM) cross-privilege copy-on-write remapping, stable page scanning, and reuse-aware cluster placement (reducing GPU memory usage by 59.8 percent), formalize the online multi-GPU placement and page-deduplication scheduling problem for $m$ GPUs of memory capacity $C$ serving a dynamic stream of serverless requests drawn from $K$ foundation models whose pages partition into static shared weights and mutating KV/activation pages with per-fault VMM remap cost $\gamma$ and scan overhead $\sigma$. Derive tight upper and lower bounds on the online competitive ratio for maximizing aggregate service rate (or minimizing peak GPU allocation plus page-fault latency) without clairvoyant knowledge of future write-mutation frequencies, and determine whether threshold-based stable-page scanning achieves an asymptotically optimal tradeoff between deduplication savings and copy-on-write fault amplification.

## Known

Driver-layer GPU memory deduplication is critical for high-density multi-tenant serverless inference clusters hosting dozens of scientific and foundation models under tight HBM memory constraints.

## Sources

- [gKSM: GPU Memory Deduplication at Driver Layer for Serverless LLM Inference (arXiv:2610.25219)](https://arxiv.org/abs/2610.25219)
