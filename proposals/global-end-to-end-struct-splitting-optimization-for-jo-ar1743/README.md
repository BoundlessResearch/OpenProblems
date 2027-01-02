# Global End-to-End Struct-Splitting Optimization for Joint Buffer-Packing, MPI Halo Exchange, and Multi-Kernel Cache Locality in Heterogeneous HPC Solvers

## Question

Let $\mathcal{F} = \{f_1, \dots, f_d\}$ be the set of fields of a logical particle/cell record with byte sizes $s(f_i) > 0$, stored for $N$ entities across a cache hierarchy with cache-line size $L > 0$, host-to-device interconnect bandwidth $B_{\text{io}} > 0$, and MPI network bandwidth $B_{\text{mpi}} > 0$.

An HPC solver executes a weighted sequence of $m$ phases $\mathcal{K} = \{K_1, \dots, K_m\}$ per time step (comprising CPU/GPU compute kernels, GPU-offload buffer-packing phases, and MPI halo-exchange phases), where phase $K_j$ has execution weight $\alpha_j > 0$ and accesses a non-empty field subset $A_j \subseteq \mathcal{F}$.

A *struct-splitting layout* is a partition $\mathcal{P} = \{S_1, \dots, S_r\}$ of $\mathcal{F}$ into disjoint physical sub-structs (stored as separate arrays of structs, or SoA when $r = d$). Under partition $\mathcal{P}$, phase $K_j$ touches every sub-struct $S_q \in \mathcal{P}$ with $S_q \cap A_j \ne \emptyset$:
1. Its transferred/loaded byte volume per entity is $V_j(\mathcal{P}) = \sum_{q : S_q \cap A_j \ne \emptyset} \sum_{f \in S_q} s(f)$, capturing wasted over-fetching of unused fields co-located in the same sub-struct.
2. Accessing $k_j(\mathcal{P}) = |\{q : S_q \cap A_j \ne \emptyset\}|$ distinct arrays simultaneously incurs a multi-stream TLB/prefetcher/index-overhead penalty $c_{\text{stream}}(k_j(\mathcal{P}))$ (non-decreasing and convex in $k_j$, capturing cache-way conflicts and hardware stream-prefetcher exhaustion when $r$ is too large).

The total end-to-end solver iteration cost is
$$\Phi(\mathcal{P}) = \sum_{j=1}^{m} \alpha_j \left(\frac{V_j(\mathcal{P})}{B_j} + c_{\text{stream}}\bigl(k_j(\mathcal{P})\bigr)\right).$$

**Open Problem (AR1743):**
1. **Exact Complexity and Approximability**: Determine the exact computational complexity of finding a partition $\mathcal{P}^{\star}$ of $\mathcal{F}$ minimizing $\Phi(\mathcal{P})$ for general hypergraphs $(\mathcal{F}, \{A_j\}_{j=1}^{m})$ under convex stream-penalty functions $c_{\text{stream}}$, and determine whether the problem admits a constant-factor polynomial-time approximation algorithm (or PTAS when maximum phase access size $|A_j|$ is bounded).
2. **Dynamic Re-Layout versus Static Compromise**: When a solver alternates between compute-dominated and offload/MPI-dominated regimes with non-stationary active-entity fractions $p_j(t) \in (0, 1]$, characterize the tight competitive ratio for deciding online whether to keep a single static partition $\mathcal{P}$ versus paying an $O(N)$ transposition cost to switch layouts dynamically.

## Known

In heterogeneous GPU-accelerated High-Performance Computing (HPC) solvers such as Smoothed Particle Hydrodynamics (SPH), host-to-device data movement and buffer packing frequently dominate offload latency. Ivkovic et al. (2026) show that splitting a monolithic logical particle struct into multiple finer-grained physical sub-structs reduces buffer-packing time by $20\%$ to $40\%$ and lowers total GPU-offloading time by $12\%$ to $25\%$.

However, physically decomposing a logical struct alters spatial cache-line locality across *all* computational kernels in the solver, changes vectorization/coalescing efficiency on both CPU and GPU, and modifies MPI halo-exchange message layouts. Ivkovic et al. evaluate only the isolated GPU-offload buffering phase and explicitly leave the global end-to-end solver execution impact -- where layout choices must simultaneously optimize multiple conflicting kernels and communication phases -- as open future work.

The exact verbatim quote appears in Section 6 (Conclusions) of Ivkovic et al. (arXiv:2606.23891, PPAM 2026, 2026-06-22) and is dual-verified in both `pdftotext -raw` and `pypdf` extractions. The paper analyzes isolated offload buffering and leaves end-to-end multi-kernel solver optimization explicitly open.

Primary source open-problem statement: "The impact of the proposed optimisations on the overall execution time of the solver remains to be investigated and will be subject of future work."

## Sources

- [Memory Layouts for GPU-Data Transfer Buffering in SPH (arXiv:2606.23891)](https://arxiv.org/abs/2606.23891)
