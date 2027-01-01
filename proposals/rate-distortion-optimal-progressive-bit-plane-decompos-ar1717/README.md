# Rate-Distortion-Optimal Progressive Bit-Plane Decompositions and SWAR Unpack Depth Lower Bounds for Zero-Overhead Multi-Precision MoE Tensor-Core Formats

## Question

Let $\mathcal{Q}_b \subset \mathbb{R}$ be a $b$-bit microscaling floating-point alphabet of size $2^b$ (such as OCP E2M1 for $b = 4$ or E3M2/E2M3 for $b = 6$), with empirical block-normalized weight distribution $P_W$ over $\mathcal{Q}_b^G$ (block size $G$, e.g., $G = 32$). A **zero-overhead progressive bit-plane code** of partition $(b_1, \dots, b_k)$ (with $\sum_{j=1}^k b_j = b$) consists of:
1. a bijection $\pi : \mathcal{Q}_b \to \{0, 1\}^{b_1} \times \dots \times \{0, 1\}^{b_k}$ storing prefix planes in disjoint cache-line/page-aligned memory regions (0 bytes extra storage overhead), and
2. for each prefix level $r \in \{1, \dots, k\}$ (reading only $B_r = \sum_{j=1}^r b_j$ bits per weight), a register-level SWAR unpack circuit $\mathcal{U}_r$ (using standard 32-bit/64-bit bitwise/shift/permute instructions of gate depth $D_r$ and instruction count $I_r$) reconstructing a valid hardware tensor-core operand $\hat{w}^{(r)} \in \mathcal{Q}_b$ (plus a per-mode scalar scale $\alpha_r$) such that at $r = k$, $\hat{w}^{(k)} = w$ with 0 ULP error.

Define the weighted multi-precision distortion vector $\mathbf{E}(\pi, \{\mathcal{U}_r\}) = (E_1, \dots, E_{k-1})$, where $E_r = \mathbb{E}_{w \sim P_W}[\|w - \alpha_r \hat{w}^{(r)}\|_2^2] / \mathbb{E}[\|w\|_2^2]$.

**Open Questions:**
1. **Successive-Refinement Gap Under Zero-Overhead Bijections:** For OCP MXFP4/MXFP6/MXFP8 distributions $P_W$ (e.g., bell-shaped MoE weight distributions), characterize the exact minimum distortion penalty $\Delta_r(P_W) = E_r^*(\text{progressive bijection}) - E_r^*(\text{standalone } B_r\text{-bit quantizer})$ across all prefix levels $r < k$, and determine whether there exists a non-standard nibble bijection $\pi$ (distinct from canonical bit-slicing `[hi2|mid1|fine1]`) that strictly dominates `[2|1|1]` simultaneously at both 2-bit and 3-bit prefixes.
2. **Minimum SWAR Unpack Instruction Count Under Register-Spill Constraints:** For a $W$-bit GPU register word ($W = 32$) packing $W / b$ native tensor-core elements, prove a tight circuit-complexity lower bound on the minimum number of basic logical/shift/lop3 SWAR instructions $I_r^*(b, B_r, \pi)$ required to unpack an arbitrary distortion-optimal bijection $\pi$ into native hardware `mxf4`/`mxf6` register layout with zero register spills.

## Known

Serving trillion-parameter Mixture-of-Experts (MoE) LLMs on unified-memory GPU clusters hits a severe host-to-device bandwidth wall when routed experts stream over NVLink-C2C or PCIe Gen5. In *MXFP4-BP211* (arXiv:2612.50342), Eduardo Fonseca audits 3.17B real MXFP4 weights (block size 32) to show a lossless conditional entropy floor of 3.6400 bits per weight (bpw), ruling out lossless 2--3 bpw compression. To provide per-request 2/3/4-bit precision scaling with zero extra RAM/disk copies, MXFP4-BP211 transposes OCP E2M1 4-bit nibbles into three page- and cache-line-disjoint bit planes `[hi2 | mid1 | fine1]`, unpacked into Blackwell FP4 Tensor Cores via 5 logical SWAR (SIMD Within A Register) operations with exact 0-ULP 4-bit recovery and 7.3% lower relative $L_2$ error at 3.04 bpw than standalone 3-bit quantization.

Beyond the specific 4-bit E2M1 `[2|1|1]` decomposition, a general architectural and information-theoretic question remains open: for an arbitrary $b$-bit microscaling floating-point format (e.g., MXFP4, MXFP6, MXFP8, NVFP4) with shared block exponent scale $s_B$ over block size $G$, what is the **Pareto-optimal progressive bit-plane partition** $(b_1, b_2, \dots, b_k)$ (with $\sum_{j=1}^k b_j = b$) and register-level SWAR bijection minimizing intermediate-prefix distortion subject to exact 0-ULP full-precision recovery and minimal register-file SWAR instruction depth?

## Sources

- [MXFP4-BP211: Zero-Overhead Progressive Bit-Plane Decomposition for Per-Request Precision Scaling on Unified-Memory Blackwell MoEs (arXiv:2612.50342)](https://arxiv.org/abs/2612.50342)
