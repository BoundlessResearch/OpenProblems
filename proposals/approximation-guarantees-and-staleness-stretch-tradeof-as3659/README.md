# Approximation Guarantees and Staleness-Stretch Tradeoffs for Traffic-Aware Hierarchical Topology Reduction in Dynamic LEO Satellite Routing

## Question

Consider a time-varying ultra-dense low Earth orbit (LEO) satellite constellation modeled as a sequence of dynamic inter-satellite link graphs $G_t = (V, E_t, w_t)$ with $|V| = N$ satellites (e.g., $N \approx 10^4$) and a time-varying traffic demand matrix $D_t$. In traffic-aware hierarchical routing architectures such as Astraea (Jiang et al., arXiv:2612.18034v1), a subset $K_t \subset V$ of demand-critical key satellites ($|K_t| \ll N$) is selected to form a sparse logical overlay $H_t$ with offline-precomputed physical substrate paths, achieving empirical 3.09x topology reduction and 6.12x Dijkstra speedup on a 9,602-satellite constellation. However, no worst-case or demand-weighted theoretical guarantee characterizes the joint tradeoff between logical compression ratio $N / |K_t|$, worst-case path stretch and link-congestion inflation, and offline precomputation staleness under orbital handovers and sudden demand shifts. Establish tight lower and upper bounds on the minimum logical skeleton size $|K_t|$ required to guarantee demand-weighted stretch at most $(1 + \varepsilon)$ and bounded congestion factor $\alpha$ across a predictable orbital window $[t, t + \Delta]$, and design an online dynamic-graph maintenance algorithm with provable sublinear update complexity per link handover.

## Known

Mega-constellation LEO networks push shortest-path and traffic-engineering control planes past real-time latency budgets. Grounded in Astraea (arXiv:2612.18034v1), this problem bridges dynamic graph spanners, hierarchical routing overlays, and non-uniform satellite traffic engineering.

## Sources

- [Astraea: Traffic-Aware Topology Reduction for Scalable Routing in LEO Satellite Networks (arXiv:2612.18034)](https://arxiv.org/abs/2612.18034)
