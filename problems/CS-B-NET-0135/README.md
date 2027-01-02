# Global Coexistence Stability and Jain-Fairness Bounds for Stochastic Entropy-Regularized RL Congestion Controllers Sharing Bottlenecks with CUBIC and BBR

## Question

Consider a shared bottleneck link of capacity $C > 0$, base round-trip propagation delay $d_0 > 0$, and FIFO buffer capacity $B > 0$ traversed simultaneously by $n_1 \ge 1$ learned congestion-control flows running a stochastic entropy-regularized policy $\pi_\theta$ (with multiplicative window update $w_i(t+1) = \phi_{\pi_\theta}(s_i(t)) \cdot w_i(t)$) and $n_2 \ge 1$ classical flows running either `CUBIC` (cubic window growth $W_{\text{cubic}}(t) = C_c (t - K)^3 + W_{\max}$ with multiplicative decrease $\beta = 0.7$) or `BBR` (pacing gain cycling over estimated bottleneck bandwidth $\hat{C}$ and minimum RTT $\hat{d}_0$).

Let $r_i(t)$ denote the long-run average throughput of flow $i \in \{1, \dots, n_1 + n_2\}$, and let
$$F(r) = \frac{\bigl(\sum_{i=1}^{n_1 + n_2} r_i\bigr)^2}{(n_1 + n_2) \sum_{i=1}^{n_1 + n_2} r_i^2} \in \left[\frac{1}{n_1 + n_2}, 1\right]$$
denote Jain's fairness index, and let $\eta_{\text{harm}} = 1 - \min_{j \in \text{classical}} (r_j / r_j^{\text{iso}})$ measure worst-case throughput harm inflicted on coexisting classical flows relative to homogeneous coexistence.

**Open Problem**:
1. **Coexistence Equilibrium & Non-Starvation Conditions**: Under the coupled fluid/hybrid dynamical system of `SER-DQN` coexisting with `CUBIC` (resp. `BBR`) at a shared bottleneck $(C, d_0, B)$, characterize necessary and sufficient conditions on the RL reward function, entropy temperature $\alpha$, and diffusion scale $\sigma$ guaranteeing that (a) the joint system admits a globally asymptotically stable equilibrium (no persistent queue oscillation or collapse), and (b) Jain's fairness satisfies $F(r) \ge 1 - \epsilon$ with bounded harm $\eta_{\text{harm}} \le \delta$ across all buffer-to-BDP ratios $B / (C d_0) \in [0.1, 4]$.
2. **Impossibility of Simultaneous Rapid Bandwidth-Step Adaptation and Zero Harm**: Prove or refute whether any memoryless (RTT-and-throughput-only) proportional RL controller that achieves $O(\log(C_2 / C_1))$-RTT convergence on a sudden capacity increase $C_1 \to C_2$ must necessarily exceed a strictly positive harm floor $\eta_{\text{harm}} > 0$ when coexisting with loss-based `CUBIC` in shallow-buffer ($B < C d_0$) regimes.

## Known

Deep reinforcement learning (DRL) congestion controllers promise faster adaptation to dynamic link capacities than classical additive-increase multiplicative-decrease (AIMD) algorithms. Mosafer (2026, arXiv:2612.23002) proposes `SER-DQN`, a stochastic entropy-regularized Double-DQN TCP congestion controller whose multiplicative Bellman operator couples an entropy-softened state value with a value-scaled Brownian diffusion term, yielding quadratic fixed points, an explicit stability basin, and a divergence boundary stabilized by a slow target-network schedule. On a fixed $1.5\text{ Mbps}$ bottleneck in `ns-3`, `SER-DQN` matches New Reno and CUBIC at $1.36\text{ Mbps}$ ($90.8\%$ utilization) with zero steady-state losses and $9.7\%$ lower mean RTT than CUBIC; under a $1.0 \to 4.0\text{ Mbps}$ bandwidth step, `SER-DQN` re-converges within $6\text{ s}$ at zero drops, whereas New Reno stalls near $2.6\text{ Mbps}$.

However, a central barrier to deploying learned congestion controllers on the public Internet is **heterogeneous bottleneck coexistence**: when a proportional/RL controller shares a FIFO or AQM bottleneck queue with classical loss-based (`CUBIC`) or model-based (`BBR`) flows, slight asymmetries in queue-building or pacing dynamics can starve classical flows or induce persistent limit cycles. Mosafer explicitly flags coexistence with CUBIC and BBR at shared bottlenecks as an unresolved prerequisite before any deployment claim.

Primary source open-problem statement: "Learned congestion controllers risk aggressiveness toward coexisting classical flows; coexistence evaluations (SER-DQN against CUBIC and BBR at shared bottlenecks) are required before any deployment claims are advanced [15; 18]."

## Sources

- [Stochastic Entropy-Regularized Deep Reinforcement Learning for TCP Congestion Control (arXiv:2612.23002)](https://arxiv.org/abs/2612.23002)
