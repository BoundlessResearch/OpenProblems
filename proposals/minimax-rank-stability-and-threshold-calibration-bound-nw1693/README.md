# Minimax Rank-Stability and Threshold-Calibration Bounds for Network Intrusion Detection Benchmarks Under Temporal Non-Stationarity and Benign Covariate Shift

## Question

Let $\mathcal{X}$ be a harmonized network-flow feature space and $\mathcal{Y} = \{0, 1\}$ denote benign ($0$) vs. malicious ($1$) flows. Consider a time-indexed sequence of flow distributions $\{P_t\}_{t=1}^T$ over $\mathcal{X} \times \mathcal{Y}$ with marginal benign distributions $P_t^{(0)}(x) = P_t(x \mid Y = 0)$ and attack distributions $P_t^{(1)}(x) = P_t(x \mid Y = 1)$. Assume bounded temporal benign drift and attack drift over adjacent windows:
$$\mathrm{TV}\!\left(P_t^{(0)}, P_{t+1}^{(0)}\right) \le \delta_0, \qquad \mathrm{TV}\!\left(P_t^{(1)}, P_{t+1}^{(1)}\right) \le \delta_1.$$

Let $f_1, f_2 : \mathcal{X} \to [0, 1]$ be two score-producing intrusion detectors trained on $t \le T_{\mathrm{tr}}$ and evaluated at deployment time $T_{\mathrm{dep}} > T_{\mathrm{val}} > T_{\mathrm{tr}}$ under a thresholded utility metric $U(f, \tau; P)$ (such as Macro-F1 or balanced accuracy). Define the true deployment advantage of $f_1$ over $f_2$ at optimal deployment thresholds as
$$\Delta_{\mathrm{dep}}(f_1, f_2) = \sup_{\tau_1 \in [0, 1]} U(f_1, \tau_1; P_{T_{\mathrm{dep}}}) - \sup_{\tau_2 \in [0, 1]} U(f_2, \tau_2; P_{T_{\mathrm{dep}}}).$$

Given a chronological validation sample $S_{\mathrm{val}}$ of size $n_{\mathrm{val}}$ drawn from $P_{T_{\mathrm{val}}}$ and a threshold selection rule $\hat{\tau}(f, S_{\mathrm{val}}) \in [0, 1]$ (comparing fixed $\hat{\tau} \equiv 0.5$ against empirical validation maximization $\hat{\tau}_{\mathrm{val}}$), a **rank reversal** occurs when
$$\mathrm{sign}\!\left(\hat{U}(f_1, \hat{\tau}_1; S_{\mathrm{test}}) - \hat{U}(f_2, \hat{\tau}_2; S_{\mathrm{test}})\right) \neq \mathrm{sign}\!\left(\Delta_{\mathrm{dep}}(f_1, f_2)\right).$$

**Open Questions:**
1. **Minimax Sample Complexity for Rank-Stable Chronological Evaluation:** Characterize the tight necessary and sufficient margin condition on $|\Delta_{\mathrm{dep}}(f_1, f_2)|$ as a function of $(\delta_0, \delta_1, T_{\mathrm{dep}} - T_{\mathrm{val}}, n_{\mathrm{val}}, n_{\mathrm{test}})$ such that validation-calibrated chronological evaluation avoids rank reversal with probability at least $1 - \eta$, uniformly over all detector pairs with bounded score calibration complexity.
2. **Exact Fixed-Threshold vs. Calibrated-Threshold Reversal Gap:** Prove tight upper and lower bounds on the excess rank-reversal probability incurred by fixed thresholding ($\tau = 0.5$) relative to validation-calibrated thresholding when benign class prevalence shifts from $\pi_{\mathrm{tr}}$ to $\pi_{\mathrm{dep}}$ and detector score distributions exhibit asymmetric tail shift under $\delta_0 > 0$.
3. **Cross-Benchmark Transfer Certificate:** Given two harmonized benchmarks $(Q_A, Q_B)$ whose benign marginals have observable classifier separability $\mathrm{TV}(Q_A^{(0)}, Q_B^{(0)}) \ge \gamma$ (e.g., Macro-F1 $= 0.995$), determine whether any covariate-reweighting estimator can certify rank stability on $Q_B$ from measurements on $Q_A$ without labeled target-domain attacks, or prove an information-theoretic impossibility threshold in $\gamma$.

## Known

Network Intrusion Detection System (NIDS) research relies heavily on public flow-level benchmark datasets such as UNSW-NB15, CSE-CIC-IDS2018, and ToN-IoT. In a large-scale measurement study of 12,869 papers and controlled evaluations on harmonized NetFlow variants, Shah et al. (arXiv:2612.46376) show that benchmark design choices can completely reverse comparative detector rankings. Specifically:
1. A dataset-origin classifier distinguishes benign traffic across the three harmonized benchmarks with Macro-F1 = 0.995, demonstrating severe benign-traffic covariate shift independent of attack composition.
2. Replacing random flow splits with chronological separation reverses the ranking between Logistic Regression and Random Forest on CSE-CIC-IDS2018 while leaving UNSW-NB15 nearly unchanged.
3. Under validation-based configuration search, the ranking reversal persists at a fixed classification threshold $\tau = 0.5$, whereas validation-selected decision thresholds eliminate the reversal.

Despite these empirical findings, network measurement lacks a rigorous statistical theory predicting when a benchmark protocol (split scheme, threshold calibration rule, and benign-population shift) preserves or inverts the true deployment ranking of competing detectors.

## Sources

- [Benchmark Choices Can Reverse Detector Rankings: A Measurement Study of Network Intrusion Detection (arXiv:2612.46376)](https://arxiv.org/abs/2612.46376)
