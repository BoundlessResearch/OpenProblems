# Automatic Register-Tile-Optimal Microkernel Synthesis for Declarative MLIR Sliced Convolution Pipelines

## Question

Consider a target SIMD/vector processor $\mathcal{M} = (R, V, L_{\text{FMA}}, U_{\text{FMA}}, B_{L1})$ specified by $R \in \mathbb{Z}_{\ge 1}$ architectural vector registers of width $V$ scalar elements, fused multiply-add (FMA) instruction latency $L_{\text{FMA}} \ge 1$ cycles, FMA issue throughput $U_{\text{FMA}} \ge 1$ instructions/cycle, and L1-cache load bandwidth $B_{L1}$ vectors/cycle.

An innermost sliced-convolution microkernel computes a register-resident output block of shape $(m_r, n_r)$ (measured in scalar rows $m_r$ and vector columns $n_r / V$, so $m_r \cdot (n_r / V)$ accumulator registers) accumulated over reduction depth $k_c \ge 1$ from packed input/filter tiles $A \in \mathbb{R}^{m_r \times k_c}$ and $B \in \mathbb{R}^{k_c \times n_r}$. A **compiler-synthesized microkernel schedule** $\sigma$ chooses:
- Register tile dimensions $(m_r, n_r)$ with $V \mid n_r$;
- Register-file partition $(r_C, r_A, r_B)$ for accumulators $r_C = m_r (n_r / V)$ and operand broadcast/vector buffers $r_A, r_B \ge 1$ satisfying the zero-spill constraint $r_C + r_A + r_B \le R$;
- An unrolled instruction schedule over the $k_c$-loop with software-pipelining distance $d \ge 1$ and latency hiding condition $r_C \ge L_{\text{FMA}} \cdot U_{\text{FMA}}$ to keep all FMA units saturated without read-after-write stalls.

Define the microkernel's arithmetic intensity (FLOPs per loaded vector) and steady-state efficiency relative to peak hardware FMA throughput $2 V U_{\text{FMA}}$:
$$\text{AI}(m_r, n_r) = \frac{2 m_r n_r}{m_r / V + n_r / V}, \qquad \eta(\sigma; \mathcal{M}) = \frac{2 m_r n_r k_c}{2 V U_{\text{FMA}} \cdot T_{\text{cyc}}(\sigma; \mathcal{M})} \in (0, 1].$$

**Open Problem (`AR1734`)**:
1. **Exact Register-Tile and Unroll Optimality**: Given arbitrary target parameters $\mathcal{M} = (R, V, L_{\text{FMA}}, U_{\text{FMA}}, B_{L1})$ and irregular boundary slices $(m_{\text{rem}}, n_{\text{rem}})$ produced by Convolution Slicing Analysis, design a deterministic polynomial-time MLIR compiler synthesis algorithm that outputs a zero-spill vector/register-allocated microkernel schedule $\sigma^*$ maximizing $\eta(\sigma; \mathcal{M})$, and prove tight lower bounds on $1 - \eta(\sigma^*; \mathcal{M})$ as a function of $R$ and $L_{\text{FMA}} U_{\text{FMA}}$.
2. **Irregular Boundary-Slice Amortization**: When $m_{\text{rem}} < m_r^*$ or $n_{\text{rem}} < n_r^*$ (non-divisible convolution shapes), characterize the exact trade-off between code-size explosion (synthesizing specialized edge microkernels), masked vector execution overhead, and zero-padding memory traffic.
3. **Formal Semantic Preservation Across Affine Lowering**: Prove a general soundness theorem for declarative MLIR Transform lowering rules showing that compiler-generated microkernels preserve bit-exact (or bounded-ulp floating-point) equivalence with the reference `linalg.conv_2d` semantics across arbitrary affine slicing maps and vector-ISA predication models.

## Known

Modern tensor compilers built on MLIR separate high-level loop/data-layout scheduling (tiling, packing, edge splitting) from low-level architecture-specific inner loops (microkernels). Ferrari et al. [arXiv:2511.18222] introduce SConvTransform, an MLIR Transform dialect extension whose `SConvOp` lowers `linalg` 2D convolutions into tiled and packed generic operations using a parametric set of affine equations guided by Convolution Slicing Analysis. While the outer tiling and packing stages are fully declarative and portable, the innermost compute microkernel must still be hand-written by the programmer for each target ISA because automatic compiler microkernel synthesis with provable register-pressure and FMA-pipeline optimality remains unimplemented.

Primary source open-problem statement: "In this work, a microkernel is also provided by the programmer, as the current version does not support automatic microkernel generation by the compiler, which will be addressed in future work."

## Sources

- [Using MLIR Transform to Design Sliced Convolution Algorithm (arXiv:2511.18222)](https://arxiv.org/abs/2511.18222)
