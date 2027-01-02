# Causal Online Dynamic Capacity Adaptation for SLO-Constrained Segmented Caching under Non-Stationary Workloads

## Question

Consider a discrete-time request sequence $\sigma = (x_1, x_2, \dots, x_T)$ drawn from a universe $\mathcal{U}$ of unit-size (or variable-size $s(x) > 0$) objects partitioned into consecutive observation epochs $k = 1, \dots, K$ of length $W$ requests each.

At the start of epoch $k$, a causal online provisioning controller $\mathcal{A}$ observes only past requests and hit/miss indicators from epochs $1, \dots, k-1$ (without future requests, future reuse distances, or offline phase labels) and selects:
1. A total resident cache capacity $B_k \in [B_{\min}, B_{\max}]$, and
2. A segmented eviction policy configuration (such as segment ratio $r_k \in [0, 1]$ splitting $B_k$ into probation and protected segments).

Maintaining capacity $B_k$ during epoch $k$ incurs a linear holding cost $c_{\text{mem}} \cdot B_k$, and resizing from $B_{k-1}$ to $B_k$ incurs an asymmetric reconfiguration/migration cost $c_{\text{up}} (B_k - B_{k-1})_+ + c_{\text{down}} (B_{k-1} - B_k)_+$, where $c_{\text{up}}, c_{\text{down}} \ge 0$. Let $H_k(\mathcal{A}) \in [0, 1]$ be the empirical hit rate achieved during epoch $k$, and let $h^{\star} \in (0, 1)$ be the target SLO. The controller must satisfy the SLO constraint with bounded cumulative violation
$$\sum_{k=1}^{K} \bigl(h^{\star} - H_k(\mathcal{A})\bigr)_+ \le V(K),$$
while minimizing total provisioning and resizing cost
$$J(\mathcal{A}; \sigma) = \sum_{k=1}^{K} \Bigl(c_{\text{mem}} B_k + c_{\text{up}} (B_k - B_{k-1})_+ + c_{\text{down}} (B_{k-1} - B_k)_+\Bigr).$$

**Open Problem (AR1738):**
1. **Optimal Causal Competitive Ratio and Regret**: Under non-stationary popularity drifts with total variation budget $V_T$ (or $M$ piecewise-stationary working-set regimes), establish tight lower and upper bounds on the competitive ratio (or dynamic regret against the best offline dynamic capacity sequence $\{B_k^{\star}\}$ satisfying the per-epoch SLO $H_k \ge h^{\star}$) achievable by any causal online controller $\mathcal{A}$ that jointly adapts $B_k$ and segment ratio $r_k$.
2. **Capacity-Violation Tradeoff**: Determine the sharp Pareto frontier between sublinear SLO violation $V(K) = o(K)$ and excess memory-cost regret $J(\mathcal{A}; \sigma) - J(\text{OPT}; \sigma)$ when miss-ratio curves $h_k(B)$ are non-convex and observable only at the deployed capacity $B_k$ (bandit feedback) versus ghost-cache shadow observations (full-information feedback).

## Known

Classical cache replacement evaluations fix a static cache capacity $B$ and maximize hit rate. In cloud and edge content-caching deployments, however, operators must meet a target hit-rate Service Level Objective (SLO) $h^{\star} \in (0, 1)$ while minimizing memory-provisioning and policy-execution costs. Tanvir and Kesidis (2026) introduce an SLO-aware evaluation methodology and the hybrid segmented caching policy GAMP, demonstrating that causally adapting the internal segment ratio $r_t \in [0, 1]$ from completed request blocks reduces required resident capacity on non-stationary Meta and synthetic traces.

While GAMP adapts the internal partition ratio $r_t$ for a fixed total capacity $B$, real-world cloud caches experience time-varying working-set sizes where static provisioning either wastes memory during troughs or violates the hit-rate SLO during demand surges. Tanvir and Kesidis explicitly leave causal dynamic adaptation of the total cache capacity $B_t$ as an open problem.

The exact verbatim quote appears in Section 1 of Tanvir and Kesidis (arXiv:2608.09820, 2026-08-10) and is reiterated in Section 7 (Conclusions and Future Work). It is dual-verified in both `pdftotext -raw` and `pypdf` extractions.

Primary source open-problem statement: "A study of dynamic adaptation of the total cache capacity B is left for future work."

## Sources

- [Performance and Cost-Aware Cache Provisioning (arXiv:2608.09820)](https://arxiv.org/abs/2608.09820)
