# Tight Capacity-Free Competitive Ratios and Exact Bicriteria Augmentation Trade-Offs for Online Shared-Backup In-Network Service Routing Under Single-Failure Scenarios

## Question

Let $R$ be a finite set of unified communication and computing resources with strictly positive capacities $C_r > 0$ for $r \in R$, let $T$ be a finite set of time slots, and let $F$ be a finite set of mutually exclusive single-failure scenarios ($|F| \ge 1$). An online demand sequence $\sigma = (d_1, \dots, d_m)$ presents demands sequentially; each $d_i$ specifies value $p_i > 0$, load $h_i > 0$, active window $I_i \subseteq T$, and a finite nonempty set $Q_i$ of protected configurations, where each $q \in Q_i$ specifies per-scenario resource usage $\delta_{r,i,q}^{(f)} \in \{0, 1\}$ for every $r \in R$ and $f \in F$. Let:
- $\epsilon_{\max} = \max_{i, r} (h_i / C_r) \in (0, 1]$ denote the maximum single-demand load-to-capacity ratio,
- $\rho = \frac{\max_i (p_i / (h_i |I_i|))}{\min_i (p_i / (h_i |I_i|))} \ge 1$ denote the value-density spread, and
- $\Delta = \max_{i, q \in Q_i, f \in F} \sum_{r \in R} \delta_{r,i,q}^{(f)} \ge 1$ denote the maximum resource footprint of a configuration in any scenario.

Under **shared-backup protection**, an admitted subset $A \subseteq \{1, \dots, m\}$ with chosen configurations $\{q_i\}_{i \in A}$ is **$\beta$-feasible** (for augmentation factor $\beta \ge 1$) if
$$
\forall r \in R,\; \forall t \in T,\; \forall f \in F,\quad \sum_{i \in A : t \in I_i} h_i \, \delta_{r,i,q_i}^{(f)} \le \beta \, C_r.
$$
Let $\mathrm{OPT}_{\mathrm{LP}}(\sigma)$ denote the fractional offline optimum at $\beta = 1$.

**Open Problem (Two-Part Tightness Characterization).**
1. **Strict No-Augmentation Competitive Ratio ($\beta = 1$):** Determine the exact optimal competitive ratio $\alpha^*(\rho, \Delta, |F|, \epsilon_{\max}) \in (0, 1]$ achievable by any deterministic (and separately, any randomized) online algorithm under strict capacity feasibility ($\beta = 1$) in the small-demand regime $\epsilon_{\max} \to 0$ as well as the general regime $\epsilon_{\max} \in (0, 1]$. Specifically, does there exist an online shared-backup algorithm achieving $\Omega(1 / \log(\rho \Delta |F|))$ competitive ratio with $\beta = 1$, or does scenario coupling force a strictly worse dependence on $|F|$?
2. **Exact Bicriteria Augmentation Frontier ($\beta > 1$):** Characterize the Pareto-optimal trade-off curve $\beta^*(\alpha; \Delta, |F|, \epsilon_{\max})$ relating target competitive ratio $\alpha \in (0, 1)$ to minimum worst-case capacity augmentation $\beta \ge 1$, and determine whether exponential scenario-pricing rules of the `RiskGuard-eta` form are asymptotically optimal on this frontier.

## Known

In-network computing networks jointly allocate link bandwidth and node compute capacity to serve arriving service demands while ensuring survivability against physical link or node failures. Li et al. (2026) formulate Online Protected Service Routing (OPSR) on a split-node graph $G_{\mathrm{aug}}$ unifying link capacities $C_e$ and compute capacities $N_v$ across a finite time horizon $T$. For each arriving demand $d = (v_s, v_t, I_d, h_d, p_d, Q_d)$ with value $p_d > 0$, resource demand $h_d > 0$, active time interval $I_d \subseteq T$, and latency-feasible protected configuration set $Q_d$, an online algorithm irrevocably decides whether to admit $d$ and select $q \in Q_d$.

Li et al. design two primal-dual pricing algorithms: `Tight-Dual OPSR` (dedicated backup) achieves competitive ratio $1/2$ against the offline LP optimum at original capacities, and `RiskGuard-eta` (scenario-shared backup across mutually exclusive failure scenarios $F$) achieves competitive ratio $1/(1+\eta)$ for parameter $\eta > 0$, both requiring explicit per-resource capacity augmentation factors. When strict original capacities are enforced without augmentation, their strict variants lose worst-case competitive guarantees, and the exact Pareto-optimal trade-off between competitive ratio and resource augmentation under scenario-shared backup remains uncharacterized.

- **Beyond Background Paper:** Li et al. (2026) prove a $1/2$ upper bound for dedicated backup under $\epsilon_{\max} = 1$ and establish bicriteria bounds for `RiskGuard-eta`, but leave open both (i) strict $\beta = 1$ competitive ratios under scenario-shared backup and (ii) lower bounds on the $(\alpha, \beta)$ augmentation frontier.
- **Degenerate Guards:** Require $C_r > 0$, $h_i > 0$, $p_i > 0$, $|I_i| \ge 1$, $|Q_i| \ge 1$, and $|F| \ge 1$ so $\rho$, $\epsilon_{\max}$, and $\mathrm{OPT}_{\mathrm{LP}}(\sigma)$ are strictly positive and well-defined.

## Sources

- [Online Protected In-Network Service Routing with Dedicated and Shared Backup (arXiv:2612.50384)](https://arxiv.org/abs/2612.50384)
