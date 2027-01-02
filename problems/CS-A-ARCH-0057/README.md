# Optimal Parallel Prefix-Free Weight Packing and Tail-Latency Bounds for Entropy-Coded Memory-Bound FPGA LLM Accelerators

## Question

Let $W \in \mathcal{Q}^{M \times K}$ be an entropy-regularized quantized weight matrix over a finite alphabet $\mathcal{Q}$ of size $q = |\mathcal{Q}|$ with empirical symbol distribution $p = (p_1, \dots, p_q)$ and Shannon entropy $H(p) = -\sum_{i=1}^q p_i \log_2 p_i$. A length-limited prefix-free code $C : \mathcal{Q} \to \{0, 1\}^*$ assigns codeword lengths $\ell_1, \dots, \ell_q \in \{1, \dots, L_{\max}\}$ satisfying Kraft's inequality $\sum_{i=1}^q 2^{-\ell_i} \le 1$, where $L_{\max}$ is bounded by the FPGA on-chip LUT/BRAM decode table budget $S_{\text{LUT}} = O(2^{L_{\max}})$.

The matrix $W$ is partitioned into $B$ tiles, each distributed across $P$ parallel hardware decoding lanes feeding a synchronized MAC array of throughput $P$ weights per cycle, streamed over an off-chip memory bus of burst width $W_{\text{bus}}$ bits and bandwidth $\beta$ bits/cycle. A balanced packing policy $\pi$ assigns the $N = M K / B$ weights of a tile into $P$ lanes $S_1, \dots, S_P$ (with $|S_j| = N / P$ or bounded skew) and aligns each lane to $W_{\text{bus}}$-bit bursts, incurring:
- **Synchronized tile latency** $T_{\text{tile}}(\pi, C) = \max_{1 \le j \le P} \lceil \frac{1}{\beta / P} \sum_{w \in S_j} \ell(C(w)) \rceil$ cycles (subject to peak per-cycle decoder throughput $D_{\max}$ bits/cycle);
- **Padding and indexing overhead** $\Delta_{\text{meta}}(\pi)$ bits for lane-offset tables and burst alignment.

**Open Problem**:
1. **Optimal Joint Length-Limited Code & Balanced Lane Packing**: Given symbol distribution $p$, lane count $P$, tile size $N$, bus width $W_{\text{bus}}$, and decoder table cap $L_{\max}$, determine the exact asymptotic gap between the optimal synchronized parallel-lane effective bit-width
   $$\bar{\ell}_{\text{eff}}^*(P, N, L_{\max}) = \min_{C, \pi} \frac{P}{N} \left( \max_{1 \le j \le P} \sum_{w \in S_j} \ell(C(w)) + \frac{\Delta_{\text{meta}}(\pi)}{P} \right)$$
   and the unconstrained Shannon entropy lower bound $H(p)$, separating the finite-blocklength straggler term $\Theta(\sqrt{(\text{Var}(\ell) \log P) / (N / P)})$ from the $L_{\max}$ truncation redundancy.
2. **Complexity & Approximation of Hardware-Constrained Multi-Lane Packing**: When lane assignments must respect matrix-multiply accumulation locality (each lane only stores rows/columns routed to a fixed MAC subset without full crossbar arbitration), prove whether minimizing $T_{\text{tile}}(\pi, C)$ over structured block-row permutations is strongly NP-hard and establish the tightest polynomial-time approximation ratio achievable in $O(MK)$ compile time.

## Known

Memory-bound batch-1 LLM decoding on edge and embedded FPGAs repeatedly streams full model weight matrices from off-chip DRAM with low arithmetic reuse. Fixed-width low-bit quantization reduces memory traffic but ignores non-uniform symbol frequencies across quantized weight distributions. Shaafi et al. (2026, arXiv:2612.42346) introduce `HuffEdge`, co-designing entropy-regularized quantization (achieving an average encoded weight length of $3.08$ bits on `Llama-3.2-1B` after knowledge distillation) with a parallel FPGA Huffman decoding engine, balanced weight packing across parallel lanes, and work-balance scheduling.

Variable-length Huffman coding introduces an intrinsic hardware tension: while average bit-length approaches the Shannon entropy $H(W)$, parallel SIMD/systolic MAC lanes must synchronize at matrix-tile boundaries, so the decode latency of $P$ parallel Huffman streams is governed by the **maximum** encoded bit-length across all $P$ lanes rather than the mean. Existing FPGA compression accelerators use heuristic packing and fixed max-codeword truncation without a tight characterization of the joint rate-distortion-straggler frontier under bounded on-chip BRAM lookup-table (LUT) budgets and fixed DRAM burst widths.

- **Self-Contained Mathematical Rigor**: All alphabet distributions, Kraft/length-limited code constraints, parallel lane-synchronization straggler costs, bus alignment overheads, and structured permutation constraints are formally specified above.
- **Unresolved Beyond Background Paper**: Shaafi et al. (2026, arXiv:2612.42346) design an empirical balanced weight-packing heuristic and parallel Huffman engine achieving $3.08$-bit average weights on `Llama-3.2-1B`, but do not derive finite-blocklength straggler lower bounds on $\bar{\ell}_{\text{eff}}^* - H(p)$ or prove approximation/hardness bounds under restricted MAC-routing locality.
- **High Research Impact**: Governs the fundamental bandwidth-area-latency limits of entropy-coded weight streaming on edge FPGAs and ASIC LLM accelerators.
- **Calibrated Difficulty**: `4.1 / 5.0` (combines length-limited source coding, multi-way number/makespan partitioning with locality constraints, and finite-blocklength order-statistic bounds).

## Sources

- [HuffEdge: A Resource-Efficient FPGA Accelerator for Memory-Bound LLM Inference via Entropy-Aware Quantization and Huffman Coding (arXiv:2612.42346)](https://arxiv.org/abs/2612.42346)
