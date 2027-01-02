# Asymptotic Welfare-Gain Scaling of Strategy-Proof Correlated Lotteries Dominating Random Serial Dictatorship

## Question

Define the maximum achievable impartial-culture expected-rank gain per agent
$$g^{*}(n, m) := \frac{G^{*}(n, m)}{n (m!)^{n}}$$
over all ex-post efficient, strategy-proof, and equal-treatment-of-equals mechanisms $f$ that weakly dominate RSD on the acceptable-houses domain $n > m \ge 3$. Determine the exact asymptotic scaling of $g^{*}(n, m)$ as $m \to \infty$:
1. In the **one-surplus-agent regime** $n = m + 1$, does $g^{*}(m + 1, m)$ remain bounded by $O(1)$ as $m \to \infty$ (matching the $1/12$ ceiling of correlated RSD mechanisms $f_{\rho}$), or can general multi-agent/multi-round correlated mechanisms achieve unbounded per-agent gain $g^{*}(m + 1, m) = \omega(1)$ (for instance, $\Theta(\log m)$ or $\Theta(m)$)?
2. In the **proportional-oversubscription regime** $n = \lceil c m \rceil$ for a fixed constant $c > 1$, what is the exact asymptotic order of $g^{*}(\lceil c m \rceil, m)$ as a function of $m$ and $c$?

## Known

Consider the classic house-allocation (random assignment) problem with $N = \{1, \dots, n\}$ agents, a set $H$ of $m$ indivisible houses, and the outside option $\varnothing \notin H$ representing receiving no house. Every agent $i \in N$ has a strict preference ordering $\succ_{i} \in \mathcal{R}$ over $H$ with all houses acceptable ($h \succ_{i} \varnothing$ for all $h \in H$). A random assignment mechanism $f$ maps each preference profile $P = (\succ_{1}, \dots, \succ_{n}) \in \mathcal{R}^{N}$ to a probability distribution over matchings, with marginal matrix $x_{i}^{f}(P, h)$ for $i \in N$ and $h \in H$, and upper-contour probabilities $x_{i}^{f}(P, U_{k}(\succ_{i}))$ for the top $k$ houses of $\succ_{i}$.

Focus on the three classical properties for random assignment mechanisms:
1. **Ex-post efficiency**: $f(P)$ is supported on Pareto-efficient matchings (equivalently, serial dictatorships);
2. **Strategy-proofness**: for every profile $P$, agent $i$, and misreport $\succ'_{i}$, $x_{i}^{f}(P) \succeq_{\succ_{i}}^{\mathrm{sd}} x_{i}^{f}(\succ'_{i}, P_{-i})$ in first-order stochastic dominance;
3. **Equal treatment of equals**: $x_{i}^{f}(P) = x_{j}^{f}(P)$ whenever $\succ_{i} = \succ_{j}$.

Random Serial Dictatorship (RSD) satisfies all three classical properties and was long known to be undominated for $n = m \le 4$ (and shown undominated at $n = m = 5$ in **Theorem 3** of `arXiv:2612.20677v1`). In **Theorem 1**, Csaji and Pejo show that whenever there are strictly more agents than houses ($n > m \ge 3$), RSD is **strictly dominated** by a family of correlated RSD mechanisms $f_{\rho}$ parameterized by any inverse-symmetric comparison rule $\rho$ on $S_{m-1}$ not concentrated on the identity: each $f_{\rho}$ is ex-post efficient, anonymous, neutral, strategy-proof, preserves the exact uniform assignment probability $x_{i}^{f_{\rho}}(P, H) = m/n$ and equal-division stochastic-dominance guarantee $x_{i}^{f_{\rho}}(P, U_{k}(\succ_{i})) \ge k/n$, and strictly dominates RSD.

To quantify the magnitude of improvement under impartial culture, Section 4 defines the **total gain** over RSD:
$$G(f) = \sum_{P \in \mathcal{R}^{N}} \sum_{i \in N} \sum_{k=1}^{m} \left( x_{i}^{f}(P, U_{k}(\succ_{i})) - x_{i}^{\mathrm{RSD}}(P, U_{k}(\succ_{i})) \right),$$
which equals $(m!)^{n}$ times the expected decrease in total expected rank across all agents under uniform i.i.d. preferences. Maximizing $G(f)$ over all mechanisms $f$ satisfying the three classical properties and weakly dominating RSD yields a linear program with optimal value $G^{*}(n, m)$. For every correlated RSD mechanism $f_{\rho}$, **Proposition 2** and **Theorem 2** prove $G(f_{\rho}) / (m!)^{n} = \frac{m+1}{12} \kappa(\rho) \le \frac{m+1}{12}$, capping the per-agent expected-rank gain at $\frac{m+1}{12n} \le 1/12$ (with last-pair RSD achieving exactly $1/72$ per agent for every $m$). Exact LP certificates establish $G^{*}(4, 3) = 72$ (attained by last-pair RSD) and $G^{*}(5, 4) = 1{,}036{,}800$ (attained by reverse RSD). However, with additional surplus agents at $m = 3$, numerical LP solutions reveal substantially larger gains beyond correlated RSD: $G^{*}(5, 3) \approx 1{,}296$ (roughly $3\times$ last-pair RSD) and $G^{*}(8, 3) \approx 733{,}099.5$ (roughly $8\times$ last-pair RSD).

## Sources

- [Improving Random Serial Dictatorship through Correlated Lotteries (arXiv:2612.20677)](https://arxiv.org/abs/2612.20677)
