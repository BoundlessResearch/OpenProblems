# Optimal Multi-Wave Split-KV Thread-Block Scheduling and Exact Makespan Lower Bounds for Heterogeneous Mixed-Length Quantized Decode Attention on Multi-SM GPUs

## Question

Consider a GPU with $W \in \mathbb{N}_{\ge 1}$ concurrent thread-block slots (wave capacity) and a decode batch of $B \in \mathbb{N}_{\ge 1}$ sequences with KV-cache lengths $L_1 \ge L_2 \ge \dots \ge L_B \ge 1$ (in token tiles). Assigning an integer split count $k_i \in \{1, \dots, L_i\}$ to sequence $i$ creates $k_i$ parallel split-attention blocks, each with execution time
$$
t(L_i, k_i) = \alpha + \beta \left\lceil \frac{L_i}{k_i} \right\rceil,
$$
where $\alpha > 0$ is per-block launch/prologue overhead and $\beta > 0$ is per-tile HBM streaming cost, followed (whenever $k_i > 1$) by a reduction kernel of cost $r(k_i) = \gamma_0 + \gamma_1 k_i$ ($\gamma_0, \gamma_1 > 0$). Under non-preemptive list scheduling of the $K = \sum_{i=1}^B k_i$ blocks onto $W$ identical slots (grouping blocks into $\lceil K / W \rceil$ waves or dynamic LPT slot assignment), let $T_{\mathrm{attn}}(k_1, \dots, k_B; W)$ denote the split-attention makespan and
$$
T_{\mathrm{total}}(k_1, \dots, k_B; W) := T_{\mathrm{attn}}(k_1, \dots, k_B; W) + \max_{i : k_i > 1} r(k_i)
$$
(or the batched reduction makespan across all sequences with $k_i > 1$).

**Open Problem.**
1. **Exact Complexity and FPTAS/PTAS Characterization:** Determine whether minimizing $T_{\mathrm{total}}(k_1, \dots, k_B; W)$ over integer split vectors $(k_1, \dots, k_B) \in \prod_{i=1}^B \{1, \dots, L_i\}$ is strongly NP-hard (as a function of $B$ and $W$), or admits an exact polynomial-time algorithm via parametric binary search on makespan $M$ coupled with concave/convex integer split feasibility.
2. **Tight Online/Zero-Profiling Competitive Ratio Across Unknown $(\alpha, \beta, \gamma_1)$:** When the hardware cost ratios $(\alpha / \beta, \gamma_1 / \beta)$ are unknown prior to execution on a new GPU architecture, determine the tightest worst-case competitive ratio (multiplicative makespan overhead) achievable by a hardware-oblivious split-selection rule compared to the offline optimum $T_{\mathrm{total}}^*$, and characterize the minimum number of profiling probes needed to recover a $(1 + \varepsilon)$-optimal policy.

## Known

During batched autoregressive LLM decoding with low-bit (e.g., INT4) quantized KV caches, sequences within a single batch exhibit highly skewed context lengths $L_1, \dots, L_B$. Conventional FlashDecoding/split-KV kernels restrict total thread blocks to a single GPU execution wave of capacity $W = S \cdot C_{\mathrm{SM}}$ (where $S$ is the number of streaming multiprocessors and $C_{\mathrm{SM}}$ is the concurrent thread-block occupancy per SM), starving long sequences of parallelism and causing severe tail-effect underutilization once short sequences finish. Lai and Hsu (2026) introduce WaveFit, which shrinks thread-block size to increase wave capacity $W$ and selects per-sequence split counts $k_i \ge 1$ using a fitted empirical execution-time model that trades off extra execution waves and partial-softmax reduction overhead against straggler latency.

However, the underlying combinatorial scheduling problem -- jointly choosing integer split counts $(k_1, \dots, k_B) \in \mathbb{N}_{\ge 1}^B$ and thread-block tile size $b$ under non-preemptive multi-wave GPU block scheduling with a reduction barrier -- lacks both an exact polynomial-time optimality characterization and tight worst-case approximation guarantees.

- **Beyond Background Paper:** Lai and Hsu (2026) fit architecture-specific empirical timing coefficients on NVIDIA H200 and explicitly note that porting to new GPUs requires recalibration; neither the exact combinatorial complexity of multi-wave split-KV makespan minimization nor hardware-oblivious competitive bounds are established.
- **Degenerate Guards:** Require $W \ge 1$, $B \ge 1$, $L_i \ge 1$, $1 \le k_i \le L_i$, and $\alpha, \beta, \gamma_0, \gamma_1 > 0$ so division by $k_i$ and makespan ratios are strictly well-defined.

## Sources

- [WaveFit: Wave-Aware Split Selection for INT4 KV-Cache Decode Attention (arXiv:2612.48034)](https://arxiv.org/abs/2612.48034)
