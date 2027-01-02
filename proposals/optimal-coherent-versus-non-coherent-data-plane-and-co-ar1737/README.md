# Optimal Coherent versus Non-Coherent Data-Plane and Control-Plane Scheduling for Heterogeneous CPU-GPU Unified Memory Pipelines

## Question

Let $G = (V, E)$ be a directed acyclic task graph where each vertex $v \in V$ is assigned to a processor type $\pi(v) \in \{\text{CPU}, \text{GPU}\}$ with base execution time $w(v) > 0$, and each directed edge $e = (u, v) \in E$ represents a shared data buffer of size $s(e) > 0$ bytes written by $u$ and read by $v$.

Let $\mathcal{M}$ be a finite set of admissible UMA memory-coherence modes (for instance, $\mathcal{M} = \{\text{WB-CC}, \text{WB-FlushInval}, \text{WB-DMABypass}, \text{UC}\}$), and let $\mathcal{C}$ be a finite set of control-plane synchronization primitives (such as driver-level kernel barriers and intra-kernel atomic polling). For each cross-processor edge $e = (u, v)$ with $\pi(u) \ne \pi(v)$:
1. Assigning mode $m(e) \in \mathcal{M}$ incurs a producer write cost $c_W(\pi(u), m(e), s(e)) \ge 0$, a consumer read cost $c_R(\pi(v), m(e), s(e)) \ge 0$, and a cache-maintenance transition cost $c_{\text{maint}}(m(e), s(e)) \ge 0$.
2. Assigning control-plane primitive $\sigma(e) \in \mathcal{C}$ incurs a synchronization latency $\tau_{\text{sync}}(\pi(u), \pi(v), \sigma(e)) \ge 0$ subject to a hardware compatibility relation $\text{Compat}(m(e), \sigma(e)) \in \{0, 1\}$ that guarantees sequential-consistency visibility and absence of stale-cache reads.
3. Because buffers sharing a physical cache line or page table attribute cannot simultaneously occupy incompatible modes, let $\mathcal{K} \subseteq \binom{E}{2}$ denote pairs of edges sharing a buffer allocation that must satisfy $m(e_1) = m(e_2)$ unless an explicit remapping barrier of cost $\rho(m(e_1), m(e_2), s) > 0$ is inserted.

A valid UMA schedule consists of start times $t: V \to \mathbb{R}_{\ge 0}$, mode assignments $m: E \to \mathcal{M}$, and compatible synchronization choices $\sigma: E \to \mathcal{C}$ such that for every $e = (u, v) \in E$:
$$t(v) \ge t(u) + w(u) + c_W(\pi(u), m(e), s(e)) + c_{\text{maint}}(m(e), s(e)) + \tau_{\text{sync}}(\pi(u), \pi(v), \sigma(e)) + c_R(\pi(v), m(e), s(e)),$$
respecting processor-capacity constraints (at most $P_{\text{CPU}}$ concurrent CPU tasks and $P_{\text{GPU}}$ concurrent GPU tasks) and buffer-compatibility constraints on $\mathcal{K}$. The objective is to minimize the pipeline makespan
$$T_{\max}(t, m, \sigma) = \max_{v \in V} \bigl(t(v) + w(v)\bigr).$$

**Open Problem (AR1737):**
1. **Offline Complexity and Approximability**: For fixed $|\mathcal{M}|, |\mathcal{C}| = O(1)$ with asymmetric write/read coherence ratios $\gamma = \max_{m,m'} c_W(\text{GPU}, m, s) / c_W(\text{GPU}, m', s) > 1$, determine whether minimizing $T_{\max}$ on series-parallel and general DAGs with buffer-sharing conflicts $\mathcal{K}$ admits a polynomial-time approximation scheme (PTAS), or prove a sharp APX-hardness lower bound as a function of $\gamma$.
2. **Online Competitive Ratio**: When task-graph edges and buffer sizes arrive online (as in dynamic LLM token-generation and heterogeneous inference pipelines), determine the tight worst-case competitive ratio achievable by any deterministic or randomized online coherence-mode selector against an omniscient offline UMA scheduler.

## Known

Heterogeneous system-on-chip (SoC) platforms such as Intel Raptor/Arrow/Lunar Lake, NVIDIA Jetson Orin, and NVIDIA DGX Spark integrate CPUs and GPUs over a single physical memory under a Unified Memory Architecture (UMA). In empirical measurements across four UMA platforms and nine real-world systems, Yang et al. (2026) demonstrate that naive memory sharing either falls back to redundant host-device copying or suffers severe correctness and performance regressions from platform-specific coherence asymmetries. Specifically, data-plane transfers depend critically on the chosen memory type (write-back `WB` versus uncacheable `UC`), hardware cache-coherence (`CC`) mode, and explicit cache-maintenance operations (flush, invalidate, or DMA write-bypass), while control-plane coordination trades off driver-triggered barriers against intra-kernel polling. On Intel Arrow Lake, for example, GPU writes with cache coherence enabled incur up to $2.07\times$ higher latency than non-coherent writes, whereas `libumsh` reduces data-plane transfer time by $16\%$ to $75\%$ and control-plane overhead by $7\%$ to $90\%$ via platform-calibrated static policies.

Despite these empirical gains, no principled algorithmic theory characterizes optimal joint selection of per-buffer memory-coherence modes and control-plane synchronization mechanisms for arbitrary heterogeneous CPU-GPU task graphs under asymmetric coherence costs.

## Sources

- [Characterizing CPU-GPU Memory Sharing over Unified Memory Architecture (arXiv:2610.13125)](https://arxiv.org/abs/2610.13125)
