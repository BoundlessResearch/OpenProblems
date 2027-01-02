# Scalable Wire-Budgeted Express-Mesh Co-Design and Deadlock-Free Multi-Flit Wormhole Adaptive Routing

## Question

Let $M_{r \times c} = (V, E_{\text{mesh}})$ be a 2D mesh of $N = r \cdot c$ routers with Manhattan distance $d_1(u, v) = |x_u - x_v| + |y_u - y_v|$. A **wire-budgeted express topology** augments $E_{\text{mesh}}$ with a set of directed/bidirectional express links $E_{\text{exp}} \subseteq \binom{V}{2}$ satisfying a realistic physical wire-and-repeater cost budget:
$$\sum_{e = (u,v) \in E_{\text{exp}}} \kappa(d_1(u, v)) \le W_{\max},$$
where each express link $e = (u, v)$ incurs pipelined traversal latency $\ell(e) = \lceil \alpha_{\text{wire}} d_1(u, v) + \beta_{\text{rep}} \rceil$ cycles.

Traffic is specified by an $N \times N$ demand matrix $\Lambda = (\lambda_{st})$ of multi-flit wormhole packets of length $L_{\text{flit}} \ge 2$ flits traversing routers with $V_C \ge 2$ virtual channels per port, each of finite buffer depth $B_{\text{flit}} < L_{\text{flit}}$ flits (true wormhole regime, where a blocked packet occupies buffers along multiple consecutive hops). A **routing and path-planning policy** $\mathcal{R}$:
- Uses only bounded route-metadata header overhead $h_{\text{hdr}} \le H_{\max}$ bits per packet and delayed congestion feedback of lag $\Delta_{\text{fb}} \ge 1$ cycles;
- Guarantees strict **wormhole deadlock freedom** (an acyclic channel dependency graph on escape virtual channels, or provable escape-channel progress under Duato's theorem) across all multi-flit packets.

Let $\theta^*(\Lambda; W_{\max}, V_C, L_{\text{flit}}, H_{\max}, \Delta_{\text{fb}})$ denote the maximum sustainable injection throughput (largest $\theta > 0$ such that all packet queues remain bounded under demand $\theta \Lambda$).

**Open Problem (`NW1719`)**:
1. **Approximation Bounds for Joint Express-Link Placement & Multi-Flit Wormhole Routing**: Prove tight polynomial-time approximation guarantees (or APX-hardness / inapproximability bounds) for jointly selecting $E_{\text{exp}}$ (under wire budget $W_{\max}$) and a deadlock-free multi-flit routing policy $\mathcal{R}$ maximizing sustainable throughput $\theta$, explicitly accounting for wormhole cross-cut buffer holding ($B_{\text{flit}} < L_{\text{flit}}$).
2. **Stability Threshold Under Delayed Quantized Feedback**: Characterize the exact critical feedback delay $\Delta_{\text{fb}}^*$ and quantization bit-width $q^*$ beyond which committed top-$K$ adaptive routing over express links exhibits congestion-collapse oscillations near saturation, and design a distributed stability-preserving reservation protocol requiring $O(\log N)$ control-plane bandwidth.
3. **Header-Metadata vs. Throughput Pareto Trade-off**: Establish tight lower bounds on the minimum route-metadata header bits $H_{\max}$ (e.g., compact segment/express-hop encoding vs. full source routing) needed to achieve within a $(1 - \varepsilon)$ factor of full-network pressure-aware Dijkstra throughput on large $N$-node express meshes.

## Known

Two-dimensional meshes are the standard on-chip and wafer-scale interconnection topology because they support simple deadlock-free dimension-order routing (DOR), but suffer severe saturation bottlenecks when heavy traffic crosses a small set of cuts. Cao and Ma [arXiv:2609.17057] propose **Budgeted Express-Mesh**, co-designing traffic-aware long-range express-link placement (under a fixed wire-length budget) with committed top-$K$ adaptive route selection driven by delayed, quantized express-link congestion and reservation signals plus a deadlock-free fallback escape channel.

While their greedy-plus-annealing placement improves saturation throughput across $8 \times 8$ and $16 \times 16$ meshes, their negative results reveal that local per-hop adaptation collapses early near saturation while full-network pressure-aware Dijkstra requires impractical global state. Scaling the co-design to large networks ($N \ge 1024$ routers), modeling realistic RC/repeater express-wire latency and area cost, bounding source-route metadata overhead, and redesigning deadlock-free path planning for true multi-flit wormhole switching (where a single packet spans multiple routers simultaneously and holds buffers across cuts) remain open.

Primary source open-problem statement: "Future work should scale to larger networks, model express-wire latency and cost more realistically, account for route-metadata and control overhead, and redesign path planning for true multi-flit wormhole traffic."

## Sources

- [Budgeted Express-Mesh: Traffic-Aware Link Placement and Deadlock-Free Adaptive Routing (arXiv:2609.17057)](https://arxiv.org/abs/2609.17057)
