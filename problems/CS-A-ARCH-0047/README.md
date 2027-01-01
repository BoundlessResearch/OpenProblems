# Exact I/O-Complexity and Roofline Optimality Bounds for Batched Mixed-Precision Weight-Quantized and 2:4 Sparse GPU GEMM Kernels

## Question

In autoregressive large language model serving on GPUs with a two-level memory hierarchy (HBM of bandwidth $\beta_{\mathrm{HBM}}$, fast on-chip SRAM/shared memory of size $M$ and bandwidth $\beta_{\mathrm{SRAM}}$, and FP16/BF16 tensor-core throughput $F$), batched linear-layer inference computes $Y = X W$ where $X \in \mathbb{R}^{B \times K}$ is stored in $b_a$-bit floating point and $W \in \mathbb{R}^{K \times N}$ is weight-quantized to $b_w < b_a$ bits (optionally combined with $2:4$ structured sparsity). Frantar, Castro, Chen, Hoefler, and Alistarh (arXiv:2408.11743v1) introduce the MARLIN kernel, empirically sustaining near-4x 4-bit quantization speedup up to batch sizes $B \in [16, 32]$ and significant gains up to $B \in [64, 128]$ via asynchronous memory access, double-buffered pipelining, and fast dequantization. Establish tight analytical I/O-complexity and compute-dequantization roofline lower and upper bounds for mixed-precision $(b_a, b_w)$-quantized (and $2:4$ sparse) matrix multiplication as a joint function of $(B, K, N, b_w, b_a, M, \beta_{\mathrm{HBM}}, F)$, characterizing the exact critical batch-size threshold $B^*(b_w, b_a, M, F/\beta_{\mathrm{HBM}})$ at which optimal schedules transition from memory-bandwidth-bound to dequantization- or tensor-core-compute-bound.

## Known

Mixed-precision quantized GPU kernels such as MARLIN drive modern LLM inference efficiency in vLLM and scientific foundation-model serving, yet optimal tiling, register-pressure, and dequantization-overlap schedules remain hand-tuned per GPU generation. Frantar et al. (arXiv:2408.11743v1) demonstrate near-ideal 4-bit batched speedups empirically, leaving exact hierarchical I/O-complexity and critical batch-size optimality theory open.

## Sources

- [MARLIN: Mixed-Precision Auto-Regressive Parallel Inference on Large Language Models (arXiv:2408.11743)](https://arxiv.org/abs/2408.11743)
