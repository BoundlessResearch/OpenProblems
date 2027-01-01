# Cache-Hierarchy and Power-Throttled Optimal Tiling for Fused Heterogeneous Matrix-Vector Ozaki-II FP64 Emulation

## Question

1. **Communication-and-Power Lower Bound**: Prove tight lower bounds on wall-clock time $T^* = \inf_{\pi} T(\pi)$ for $s$-modulus Ozaki-II FP64 matrix multiplication on a dual-pipeline $(\mathsf{M}, \mathsf{V})$ core subject to cache capacities $(C_{L1}, C_{L2})$, bandwidth ceilings $(B_{L1}, B_{L2})$, INT32 accumulator overflow bounds, and concave power-frequency throttling $f(u_{\mathsf{M}}, u_{\mathsf{V}})$.
2. **Optimal Blocking and Reduction Period**: Characterize the exact optimal tuple $(M_c^*, N_c^*, K_c^*, K_r^*)$ as an explicit function of $(s, C_{L1}, C_{L2}, B_{L2}, R_{\mathsf{M}}, R_{\mathsf{V}}, P_{\max})$, and determine the exact threshold ratio $B_{L2} / R_{\mathsf{M}}$ at which fusing Barrett reduction in-core strictly dominates unfused INT32 accumulation under power capping.
3. **Adaptive Exponent-Range Guard Coupling**: Determine an optimal online policy for selecting the modulus count $s$ and fallback threshold (replacing static 36-bit/48-bit row-exponent guards) that minimizes expected wall-clock time while guaranteeing componentwise relative error below $2^{-52}$.

## Known

On modern server CPUs such as dual-socket 64-core Intel Xeon Gold 6548Y+ processors (peak $5.12\text{ TFLOPS}$ FP64 at $2.50\text{ GHz}$ base clock; $4.05\text{ TFLOPS}$ sustained by oneMKL at order $16\text{k}$), Intel Advanced Matrix Extensions (AMX) execute INT8 matrix products at $64\times$ the FP64 throughput but lack native FP64 instructions. Using the Ozaki-II Chinese Remainder Theorem (CRT) decomposition into $s$ exact INT8 modular products, Zhang (2026) engineered `Intel-AMX-Ozaki-FP64` around a hand-tuned fused in-core AMX and AVX-512 loop that overlaps Barrett modular reduction on vector units with AMX tile multiplications. On two sockets at order $16\text{k}$, this design reaches $12.99\text{ TFLOPS}$ on real DGEMM at $s = 16$ ($3.21\times$ oneMKL) and $22.86\text{ TFLOPS}$ on complex ZGEMM at $s = 18$ ($5.05\times$ oneMKL).

However, Zhang's measurements expose two coupled hardware bottlenecks that classical homogeneous GEMM tiling models fail to capture:
1. **L2 Bandwidth Ceiling**: At peak rate, the fused kernel consumes $64\text{ bytes/cycle}$ of operands while L2 sustains only about $50\text{ bytes/cycle}$, starving the tile engine unless modular reduction and operand reuse are co-scheduled across the cache hierarchy.
2. **Power-Limited Frequency Throttling**: On a power-capped server, reducing cycle count per step by $21.5\%$ (worth $27\%$ at a fixed clock) delivers only $20\%$ net speedup because simultaneous AMX and AVX-512 execution triggers clock-frequency down-binning.

With next-generation tile instructions (e.g., Diamond Rapids) and revised L1/L2/L3 cache hierarchies, determining provably optimal blocking and instruction interleaving schedules across heterogeneous matrix-vector pipelines remains open.

Primary source open-problem statement: "How to rearrange blocking and instruction order around these instructions and the new cache hierarchy remains an open question, to be answered on silicon."

## Sources

- [Boosting FP64 Linear Algebra on Intel Xeon with AMX via the Ozaki-II Scheme (arXiv:2612.49098)](https://arxiv.org/abs/2612.49098)
