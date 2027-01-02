# Minimax-Optimal Online Congestion-Threshold Estimation for Sparse-Probe Network Clock Synchronization

## Question

Consider a single-hop or $H$-hop network path carrying background cross-traffic with unknown, time-varying forward and reverse queuing delay distributions $(Q_t^{+}, Q_t^{-})$ at probe index $t = 1, \dots, T$, where synchronization probes arrive at a sparse rate $\lambda_{\text{sync}} \ll \lambda_{\text{data}}$ (inter-probe interval $\Delta > 0$). Let the local clock evolve with bounded frequency skew $|\omega| \le \omega_{\max}$ and true offset $o_t \in \mathbb{R}$.

At probe $t$, switches mark the packet with indicator $M_t(\theta_t) = \mathbf{1}[Q_t^{+} > \theta_t \text{ or } Q_t^{-} > \theta_t]$ using an online threshold $\theta_t \ge 0$. Unmarked probes ($M_t(\theta_t) = 0$) yield a noisy offset measurement
$$\hat{o}_t = o_t + \frac{Q_t^{+} - Q_t^{-}}{2},$$
with bounded queuing-asymmetry error, whereas marked probes are discarded (causing the estimator $\tilde{o}_t$ to extrapolate via the local oscillator, accumulating drift variance $\sigma_{\text{drift}}^2(\Delta \cdot \tau_t)$ over the elapsed unmarked gap $\tau_t$).

An online threshold-adaptation policy $\mathcal{A}$ updates $\theta_t$ using only the sparse history $\{(M_s(\theta_s), \hat{o}_s \mathbf{1}[M_s = 0])\}_{s < t}$ (without access to high-frequency TCP packet telemetry). Its performance is measured by the cumulative squared clock-offset error
$$R_T(\mathcal{A}) = \frac{1}{T} \sum_{t=1}^{T} \mathbb{E}\bigl[(\tilde{o}_t - o_t)^2\bigr] - \inf_{\theta^{\star} \ge 0} \frac{1}{T} \sum_{t=1}^{T} \mathbb{E}\bigl[(\tilde{o}_t(\theta^{\star}) - o_t)^2\bigr].$$

**Open Problem (NW1722):**
1. **Minimax Sample Complexity and Regret under Sparse Probes**: For heavy-tailed or bursty queuing delay families (e.g., sub-exponential or Pareto tails with unknown scale and drift rate), determine the minimax-optimal online regret rate $R_T^{\star}$ achievable when only sparse probe observations (with censoring when $M_t(\theta_t) = 1$) are available to adapt $\theta_t$.
2. **Non-Stationary Tracking**: Under piecewise-stationary or smoothly drifting cross-traffic utilization $\rho(t) \in [0, 1)$, characterize the exact threshold-tracking error as a function of the probe interval $\Delta$, oscillator drift variance $\sigma_{\text{drift}}^2$, and traffic variation budget $V_T$, and determine whether bandit/censored feedback strictly worsens the optimal rate compared to observing raw switch queue depths.

## Known

High-precision network clock synchronization protocols (such as Precision Time Protocol, PTP) suffer from asymmetric and variable packet queuing delays along multi-hop switch paths, which corrupt one-way delay and clock-offset estimates. Deshpande et al. (2026) demonstrate that marking synchronization packets at switches whenever instantaneous queue occupancy exceeds a congestion threshold $\theta$ allows the receiver to filter out congested probes, reducing root-mean-squared (RMS) clock-offset estimation error by $30\%$ to $80\%$ across network regimes.

Selecting the optimal congestion-marking threshold $\theta$ balances a fundamental statistical trade-off: a threshold that is too low discards too many probes (starving the clock filter and inflating clock-drift variance between updates), whereas a threshold that is too high admits heavily queued probes (inflating delay-asymmetry bias). Because synchronization probes are transmitted at orders-of-magnitude lower rates than TCP data traffic, very few probe samples are available per traffic epoch. Deshpande et al. rely on offline or model-based threshold selection and explicitly leave online threshold estimation under this sparse-observation constraint open.

The exact verbatim quote appears in Section V of Deshpande et al. (arXiv:2604.12961, 2026-04-14) immediately following the remark that synchronization packets are sent far less frequently than TCP packets, leaving far fewer observations for online estimation. The quote is dual-verified in both `pdftotext -raw` and `pypdf` extractions.

Primary source open-problem statement: "We note the promise of online estimation under this constraint and explore it in future work."

## Sources

- [Improving Network Clock Synchronization by Marking Congestion (arXiv:2604.12961)](https://arxiv.org/abs/2604.12961)
