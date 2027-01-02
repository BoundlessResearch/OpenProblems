# Online Deadline- and Input-Adaptive Shared Last-Level Cache Bypassing for Irregular Accelerator Workloads

## Question

Consider a shared LLC of capacity $C$ cache lines shared between $M_{\text{CPU}}$ general-purpose cores and $M_{\text{acc}}$ hardware accelerators executing a sequence of irregular accelerator jobs $J_1, J_2, \dots, J_T$. Each job $J_t$ is defined by:
1. A hard or soft completion deadline $D_t > 0$ relative to its release time $r_t$.
2. An unknown input-dependent memory access trace $\sigma_t = (a_{t,1}, \dots, a_{t,L_t})$ drawn from a family of irregular graph-structured distributions $\mathcal{P}_t$ (whose reuse-distance histogram $f_t(d)$ may shift abruptly from job $J_{t-1}$ to $J_t$).

At each memory access $a_{t,i}$ of accelerator job $J_t$, an online cacheability controller $\mathcal{A}$ decides a binary action $b_{t,i} \in \{0, 1\}$ ($1$ = allocate in shared LLC, $0$ = bypass LLC directly to DRAM), subject to a finite hardware metadata budget of $S$ bits (e.g., compact reuse Bloom filters or sampled tag directories). Let $T_{\text{exec}}(J_t; b_t, \mathcal{A})$ be the resulting completion time of job $J_t$ under LLC hit latency $\ell_{\text{LLC}}$ and DRAM miss latency $\ell_{\text{DRAM}} \gg \ell_{\text{LLC}}$, and let $\Delta_{\text{CPU}}(b_t)$ denote the concurrent CPU slowdown induced by accelerator LLC occupancy.

The controller seeks to minimize the joint objective of deadline miss rate and CPU interference:
$$\mathcal{L}_T(\mathcal{A}) = \frac{1}{T} \sum_{t=1}^{T} \Bigl(\mathbf{1}\bigl[T_{\text{exec}}(J_t; b_t, \mathcal{A}) > D_t\bigr] + \lambda \cdot \Delta_{\text{CPU}}(b_t)\Bigr),$$
for a given trade-off weight $\lambda > 0$.

**Open Problem (AR1739):**
1. **Input-Adaptive Competitive and Regret Bounds**: When each job's reuse distribution $f_t$ changes adversarially or piecewise-stationarily across inputs (modeling GNNs on heterogeneous graphs), determine the tight competitive ratio (or dynamic regret against an oracle that knows each job's reuse histogram $f_t$ in advance) achievable by a hardware-bounded online bypassing controller using $S = O(\text{polylog}(C))$ state bits.
2. **Metadata-Accuracy Tradeoff**: Prove a lower bound on the minimum online hardware metadata $S$ required to distinguish cache-friendly hub-vertex streams from streaming edge-list accesses fast enough to prevent deadline misses when $\ell_{\text{DRAM}} / \ell_{\text{LLC}}$ grows and $D_t$ is tight.

## Known

Heterogeneous SoCs share a Last-Level Cache (LLC) between general-purpose CPU cores and specialized hardware accelerators executing real-time or latency-constrained kernels. Agarwal, Mathur, and Panda (2026) introduce HyDRA, a deadline- and reuse-aware LLC cacheability controller that dynamically decides which accelerator memory streams should allocate in versus bypass the shared LLC to minimize accelerator deadline misses while protecting CPU performance.

HyDRA relies on the assumption that an accelerator kernel's memory-reuse profile remains largely stable across inputs, allowing reuse classification learned offline or during warm-up to remain valid throughout execution. However, irregular workloads such as Graph Neural Networks (GNNs), sparse matrix-vector kernels, and dynamic graph analytics exhibit sharply varying access locality and reuse distances across different input graphs and subgraphs. Agarwal et al. explicitly identify extending deadline- and reuse-aware shared LLC management to input-varying irregular workloads as an open problem.

The exact verbatim quote appears in the concluding discussion of Agarwal, Mathur, and Panda (arXiv:2605.08908, 2026-05-09) and is dual-verified in both `pdftotext -raw` and `pypdf` extractions. The paper assumes input-invariant reuse profiles and explicitly leaves input-varying irregular workloads such as GNNs open.

Primary source open-problem statement: "Workloads, such as GNNs, with varying access patterns and reuse across input sets can be investigated as future work."

## Sources

- [HyDRA: Deadline and Reuse-Aware Cacheability for Hardware Accelerators (arXiv:2605.08908)](https://arxiv.org/abs/2605.08908)
