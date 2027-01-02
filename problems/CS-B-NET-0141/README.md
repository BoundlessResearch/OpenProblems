# Approximation Complexity and Polynomial-Time Pricing Oracles for Column-Generation Switching Optimization in Repeaterless Quantum Networks

## Question

Let $G = (V, E)$ be a repeaterless optical quantum network graph with a set of QKD user-pair demands $\mathcal{D} \subseteq \binom{V}{2}$, where each optical node $v \in V$ has bounded quantum transmitter/receiver port counts $(t_v, r_v) \in \mathbb{Z}_{\ge 0}^2$ and optical switch cross-connect constraints, and each fiber link $e \in E$ has attenuation loss $\alpha(e) > 0$.

A *feasible switch configuration* $c \in \mathcal{C}$ is a set of link-disjoint (or wavelength-disjoint) optical paths $\{P_d\}_{d \in S_c}$ serving a subset $S_c \subseteq \mathcal{D}$ of demands simultaneously without exceeding any node's port capacities $(t_v, r_v)$ or switch blocking constraints, where each served demand $d \in S_c$ achieves a physical-layer secret-key rate $R_d(P_d) = f\bigl(\sum_{e \in P_d} \alpha(e)\bigr) \ge 0$ (strictly decreasing in cumulative optical loss).

The Master LP assigns time-sharing weights $x_c \ge 0$ ($\sum_{c \in \mathcal{C}} x_c \le 1$) to configurations $c \in \mathcal{C}$ to maximize weighted key-rate utility (or minimum demand satisfaction $\tau$) subject to $\sum_{c \in \mathcal{C}} R_d(c) x_c \ge \tau \cdot w_d$ for all $d \in \mathcal{D}$. Given non-negative dual multipliers $\pi = (\pi_d)_{d \in \mathcal{D}}$ and convexity dual $\mu \ge 0$ from the Restricted Master Problem, the **Quantum Switching Pricing Problem (QSPP)** asks to compute
$$c^{\star}(\pi) \in \arg\max_{c \in \mathcal{C}} \sum_{d \in S_c} \pi_d \cdot R_d(P_d) - \mu.$$

**Open Problem (NW1724):**
1. **Approximation Complexity of QSPP**: Establish the exact complexity and approximability of QSPP when $R_d(P_d)$ decays exponentially with path attenuation $\sum_{e \in P_d} \alpha(e)$ under node port limits $(t_v, r_v)$: determine whether QSPP admits a constant-factor polynomial-time approximation algorithm on general graphs (or a PTAS on bounded-treewidth / planar metropolitan QKD topologies), or prove APX-hardness / $\Omega(n^{\epsilon})$ inapproximability.
2. **Approximate-Pricing Column Generation Convergence**: Given an $\alpha$-approximate polynomial-time pricing oracle ($\alpha \in (0, 1)$) for QSPP, characterize the tight iteration complexity $T(\alpha, \epsilon, |\mathcal{D}|)$ required for stabilized column generation (or multiplicative-weights master updates) to guarantee an $(\alpha - \epsilon)$-optimal switching schedule for the Master LP.

## Known

Repeaterless Quantum Key Distribution (QKD) networks share expensive quantum transmitters/receivers and dark-fiber optical links across multiple user pairs by time-sharing optical circuit switches. Because the number of valid simultaneous optical-switch configurations grows exponentially with network size, Troyano Olivas et al. (2026) formulate optimal switching schedules as a linear program (LP) over all feasible network configurations and solve it via delayed column generation, avoiding explicit enumeration of every configuration.

While column generation renders medium-scale instances tractable, each master-LP iteration requires solving a combinatorial *pricing subproblem* that finds a feasible optical-switch configuration maximizing reduced cost under the current dual variables. In Section V, the authors report that solving this pricing problem remains the dominant computational bottleneck and explicitly leave fast approximate/heuristic pricing algorithms with provable convergence properties as open future work.

The exact verbatim quote appears in Section V (Conclusions) of Troyano Olivas et al. (arXiv:2604.20338, 2026-04-22) and is dual-verified in both `pdftotext -raw` and `pypdf` extractions. The paper solves the pricing problem via exact enumeration/MIP solvers and explicitly leaves fast approximate pricing methods open.

Primary source open-problem statement: "Future work should address the exploration of heuristic approaches for solving the pricing problem."

## Sources

- [Column Generation for the Optimization of Switching in Repeaterless Quantum Networks (arXiv:2604.20338)](https://arxiv.org/abs/2604.20338)
