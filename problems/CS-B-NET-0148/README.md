# Exact Conditions for Optimality-Preserving Restricted Photonic Topology Classes in Arbitrary Collective Communication

## Question

Let $V = \{0, 1, \dots, N-1\}$ be a scale-up domain of $N$ accelerators, each equipped with $d \in \mathbb{N}_+$ bidirectional optical transceivers of link rate $r > 0$, interconnected via a reconfigurable optical circuit switch with reconfiguration latency $\delta > 0$.
- The **full feasible topology space** $\mathcal{G}_{N, d}$ consists of all directed (or undirected) multigraphs $G = (V, E)$ on $N$ vertices with in-degree and out-degree at most $d$ at every vertex.
- A **$\tau$-step collective communication pattern** is a finite sequence of traffic demand matrices $\mathcal{C} = (D^{(1)}, D^{(2)}, \dots, D^{(\tau)})$, where $D^{(s)} \in \mathbb{R}_{\ge 0}^{N \times N}$ specifies the message volume to be transferred in step $s$ (with causal dependency that step $s+1$ begins only after step $s$ completes, or under pipelined chunked dependencies).
- A **photonic switching schedule** over a candidate topology class $\mathcal{T} \subseteq \mathcal{G}_{N, d}$ partitions $\{1, \dots, \tau\}$ into $K$ contiguous intervals $I_1, \dots, I_K$ and assigns each interval $I_j$ a topology $G_j \in \mathcal{T}$ (and fractional multi-commodity routing flows on $G_j$ satisfying capacity $r$ per link). Its total makespan is:
  $$T(\mathcal{C}; (I_j, G_j)_{j=1}^K) = (K - 1)\delta + \sum_{j=1}^K \sum_{s \in I_j} L(D^{(s)}, G_j),$$
  where $L(D^{(s)}, G_j)$ is the minimum link-congestion transfer time of demand matrix $D^{(s)}$ routed over topology $G_j$.

Let $\text{OPT}(\mathcal{C}, \mathcal{T}, \delta)$ denote the infimum makespan achievable using topologies strictly from $\mathcal{T}$, and let $\text{OPT}^*(\mathcal{C}, \delta) = \text{OPT}(\mathcal{C}, \mathcal{G}_{N, d}, \delta)$ denote the global optimum over all degree-$d$ topologies.

### Open Problem
1. **Exact Sufficiency Characterization**: Determine necessary and sufficient structural conditions on a collective family $\mathfrak{C}$ (e.g., symmetry group $\text{Aut}(\mathcal{C})$, rank/circulant structure, or step-wise demand sparsity) and a polynomial-size restricted topology class $\mathcal{T} \subset \mathcal{G}_{N, d}$ (with $|\mathcal{T}| = \text{poly}(N, \tau)$) such that for all $\mathcal{C} \in \mathfrak{C}$ and all reconfiguration latencies $\delta > 0$:
   $$\text{OPT}(\mathcal{C}, \mathcal{T}, \delta) = \text{OPT}^*(\mathcal{C}, \delta)$$
   (exact optimality preservation), or more generally $\text{OPT}(\mathcal{C}, \mathcal{T}, \delta) \le (1 + \epsilon)\,\text{OPT}^*(\mathcal{C}, \delta)$ for a prescribed $\epsilon > 0$.
2. **Complexity Dichotomy for Arbitrary Collectives**: Establish whether, for arbitrary $\tau$-step collectives $\mathcal{C}$ with $\tau = O(\log N)$, there exists a universal restricted topology class $\mathcal{T}(\mathcal{C})$ computable in $\text{poly}(N, \tau)$ time that guarantees a $(1 + o(1))$-optimal photonic switching schedule, or prove an NP-hardness / inapproximability threshold showing that any polynomial-size topology restriction must incur a constant-factor makespan gap $\Omega(1)$ on general collectives.

## Known

Co-packaged silicon photonics and optical circuit switches (OCS) are emerging as the primary scaling path for multi-hundred-GPU scale-up AI domains due to their superior bandwidth density and energy efficiency over copper interconnects. Unlike packet-switched electrical fabrics, photonic circuit switches enforce degree-bounded matching topologies that incur a non-zero reconfiguration delay $\delta > 0$ whenever the switch state changes.

In *Harvest* (Rahman et al., 2026), the authors formulate adaptive photonic switching schedule synthesis for collective communication (such as AllReduce, AllGather, ReduceScatter, and AllToAll) as a Mixed-Integer Second-Order Cone Program (MISOCP) that jointly selects per-phase physical circuit topologies and multi-step routing/reconfiguration schedules. While the exact MISOCP solves instances up to 64 GPUs, the combinatorial explosion of the unconstrained matching/topology space prevents scaling to larger clusters. To obtain polynomial-time synthesis for specific algorithms like Recursive Doubling AllReduce, Harvest restricts the candidate topology search space to structured topology classes that remain optimal over contiguous intervals of collective steps. Whether and under what exact mathematical conditions such restricted topology classes suffice without compromising makespan optimality for *arbitrary* collective communication schedules remains open.

- **Structured Collectives**: Rahman et al. (2026) show that for Recursive Doubling AllReduce (where step $s$ communicates across XOR-distance $2^{s-1}$), restricting the topology space to symmetric power-of-two / interval-aggregated matchings preserves optimality and enables polynomial-time dynamic programming over interval partitions.
- **Birkhoff-von Neumann and Oblivious Optical Schedules**: Classic Birkhoff-von Neumann decomposition applies to a *single* static traffic matrix ($K = 1$ or $\delta = 0$), and oblivious rotor-switch designs (e.g., RotorNet, Sirius) achieve constant-factor throughput on uniform/skewed static demands, but neither captures causal multi-step collective dependencies where reconfiguring mid-collective trades $(K-1)\delta$ switching delay against multi-hop congestion across heterogeneous step matrices $D^{(s)}$.
- **Core Obstacle**: When consecutive collective steps $D^{(s)}$ and $D^{(s+1)}$ lack a shared algebraic symmetry (e.g., hybrid 3D-parallelism combining ring, Swing, and irregular MoE AllToAll), the optimal interval-averaged topology $G_j \in \mathcal{G}_{N, d}$ can be a non-obvious expander-like superposition that lies outside standard circulant or tree/ring classes.

Primary source open-problem statement: "It is interesting to understand the precise conditions under which restricted topology classes suffice for arbitrary collectives in future work."

## Sources

- [Harvest: Adaptive Photonic Switching Schedules for Collective Communication in Scale-up Domains (arXiv:2602.09188)](https://arxiv.org/abs/2602.09188)
