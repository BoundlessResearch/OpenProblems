# Information-Theoretic Tightness of TCAM Splitting-Ratio Quantization Degradation and Minimax Systematic-Rounding Bounds in Destination-Shared Segment Routing

## Question

Let $G = (V, E)$ be a directed capacitated network ($|V| = n \ge 2$, link capacities $c_e > 0$ for $e \in E$) with a traffic demand matrix $D = (d_{s,t})_{s,t \in V} \ge 0$ and a continuous 2-segment routing policy $\alpha$ with splitting ratios $\alpha_{t,k} \in [0, 1]$ (destination-shared across sources $s$ for each destination $t \in V$, $\sum_{k \in V} \alpha_{t,k} = 1$) achieving continuous maximum link utilization
$$
U(\alpha) := \max_{e \in E} \frac{1}{c_e} \sum_{s, t \in V} d_{s,t} \sum_{k \in V} \alpha_{t,k} \, g_e(s, k, t),
$$
where $g_e(s, k, t) \in [0, 1]$ is the fraction of flow routed from $s$ to $t$ via midpoint $k$ traversing link $e$. Let $b \in \mathbb{N}_{\ge 1}$ be the TCAM bit-precision parameter ($q = 2^{-b}$), and let $\mathcal{A}_b$ denote the set of all destination-shared quantized policies $\widehat{\alpha}$ satisfying $\widehat{\alpha}_{t,k} \in \{0, q, 2q, \dots, 1\}$ and $\sum_{k \in V} \widehat{\alpha}_{t,k} = 1$ for every $t \in V$.

**Open Problem.**
1. **Minimax Quantization Degradation Bound:** Determine the tight worst-case multiplicative and additive MLU degradation
   $$
   \Delta^*(n, |E|, b) := \sup_{(G, c, D, \alpha)} \; \inf_{\widehat{\alpha} \in \mathcal{A}_b} \frac{U(\widehat{\alpha}) - U(\alpha)}{U(\alpha)}
   $$
   as a function of $(n, |E|, b)$ (normalized by $U(\alpha) > 0$), and determine whether deterministic discrepancy-based rounding (e.g., Beck-Fiala / Bansal-type rounding over the link-flow incidence matrix) achieves strictly smaller worst-case degradation than independent or systematic randomized rounding analyzed via Bernstein's inequality.
2. **Tight High-Dimensional Concentration Rate:** For source-agnostic systematic rounding $\widehat{\alpha}^{\mathrm{sys}}$ with precision $q = 2^{-b}$, establish a matching lower bound or strictly tighter upper bound on $\mathbb{E}[U(\widehat{\alpha}^{\mathrm{sys}})] - U(\alpha)$ in terms of the maximum link degree, flow-concentration variance $\sigma_e^2$, and $\log |E|$, closing the asymptotic gap left by scalar union-bound Bernstein analysis.

## Known

In Segment Routing (SR) traffic engineering, an optimal continuous routing policy assigns real-valued splitting ratios $\alpha_{s,t,k} \in [0, 1]$ ($\sum_k \alpha_{s,t,k} = 1$) across intermediate segments $k \in V$ to minimize the maximum link utilization (MLU) $U^*$. Practical switch hardware (TCAM / weighted ECMP group tables) enforces a finite precision grid of $b$-bit dyadic fractions $Q_b = \{0, 2^{-b}, 2 \cdot 2^{-b}, \dots, 1\}$ (e.g., $2^{-b} = 1/64$ for $b = 6$). Wang and Tan (2026) propose destination-shared (source-agnostic) systematic rounding onto $Q_b$ and apply Bernstein's concentration inequality to derive the first analytical upper bound on the resulting MLU degradation $\Delta U = U(\widehat{\alpha}) - U^*$.

While their Bernstein bound proves finite-precision quantization stability, empirical evaluations on real topologies reveal a substantial gap between the concentration upper bound and realized MLU degradation. Whether tighter high-dimensional / dependent-rounding concentration inequalities (or deterministic discrepancy-theoretic rounding) can strictly close this gap, and what the minimax-optimal worst-case MLU degradation is over all $n$-node topologies under $b$-bit precision and destination sharing, remain open.

- **Beyond Background Paper:** Wang and Tan (2026) prove a scalar Bernstein upper bound for $q = 1/64$ systematic rounding and note that tighter high-dimensional probabilistic inequalities are needed to close the empirical gap; neither matching lower bounds nor deterministic discrepancy-rounding optima are known.
- **Degenerate Guards:** Require $n \ge 2$, $|E| \ge 1$, $b \ge 1$, $c_e > 0$ for all $e \in E$, and $U(\alpha) > 0$ so relative MLU degradation is well-defined and free of division by zero.

## Sources

- [Quantization-Induced Performance Degradation in Segment Routing: A Concentration Inequality Analysis (arXiv:2611.32838)](https://arxiv.org/abs/2611.32838)
