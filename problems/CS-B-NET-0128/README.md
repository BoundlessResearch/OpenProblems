# Cost-Optimal Multi-Stage Cascade Routing and Minimax Detection-Latency Trade-Offs for Ensemble Network Intrusion Detection Under Line-Rate Query Budgets

## Question

Consider a network traffic distribution $\mathcal{P}$ over flow-feature pairs $(x, y) \in \mathcal{X} \times \mathcal{Y}$, where $\mathcal{Y} = \{0, 1, \dots, K\}$ ($K \ge 1$) represents benign traffic ($0$) and $K$ distinct attack classes. Suppose an operator has $M \ge 2$ ordered detectors $f_1, \dots, f_M : \mathcal{X} \to \Delta(\mathcal{Y})$ with strictly increasing per-flow inference costs $0 < c_1 < c_2 < \dots < c_M$ and known stage-wise conditional error profiles. A **$M$-stage cascade policy** $\pi = (g_1, \dots, g_{M-1}, h_1, \dots, h_M)$ consists of deferral rules $g_j : \mathcal{X} \times \Delta(\mathcal{Y})^j \to \{0, 1\}$ (where $g_j = 1$ escalates flow $x$ to stage $j+1$ and $g_j = 0$ exits at stage $j$) and exit decision rules $h_j$.

Let $C(\pi) := \mathbb{E}_{(x, y) \sim \mathcal{P}} \left[ c_1 + \sum_{j=1}^{M-1} c_{j+1} \prod_{r=1}^j g_r(x, f_{1:r}(x)) \right]$ be the expected per-flow inference cost, and let $R(\pi) := \mathbb{E}_{(x, y) \sim \mathcal{P}}[\ell(y, \widehat{y}_\pi(x))]$ be the expected cost-sensitive multi-class intrusion detection risk (weighting false negatives on attack classes higher than false positives).

**Open Problem.** Given a strict average per-flow query budget $B \in [c_1, \sum_{j=1}^M c_j]$ and $N$ labeled calibration flows:
1. **Optimal Multi-Class Cascade Characterization:** Characterize the Bayes-optimal deferral policy $\pi^*(B) = \arg\min_{\pi : C(\pi) \le B} R(\pi)$ when the $M$ detectors have correlated errors across the $K$ attack classes (beyond simple single-model confidence thresholding), and determine when a dynamic-programming threshold policy over posterior uncertainty is exact versus strictly suboptimal compared to joint ensemble-combiner routing.
2. **Finite-Sample Excess Risk and Cost-Violation Bounds:** Establish tight minimax sample-complexity bounds on the number of calibration flows $N(\varepsilon, \delta; M, K)$ required to learn a cascade $\widehat{\pi}$ achieving simultaneously $R(\widehat{\pi}) \le R(\pi^*(B)) + \varepsilon$ and $C(\widehat{\pi}) \le B + \varepsilon$ with probability at least $1 - \delta$ under non-stationary attack-class priors.

## Known

Network intrusion detection systems (IDS) increasingly combine lightweight packet/flow classifiers with high-capacity large language model (LLM) ensembles to detect complex, previously unseen multi-class network attacks. Abdallah (2026) evaluates parallel LLM ensembles (`ENS-LLM-IDS`) on network traffic logs and shows strong detection accuracy, but invoking every model in a full ensemble on every network flow violates line-rate throughput and latency constraints. Designing multi-stage deferral cascades that route easy flows to cheap local models and escalate only uncertain flows to stronger models -- while bounding multi-class attack misclassification risk under a strict average query-cost budget -- remains open.

- **Correlated Model Errors:** When cheaper and more expensive detectors share systematic miscalibration on novel attack classes, naive max-probability deferral fails to escalate high-confidence wrong predictions, creating an unbounded gap relative to the Bayes-optimal cascade.
- **Degenerate Guards:** Require $M \ge 2$, $K \ge 1$, $0 < c_1 < \dots < c_M$, $B \ge c_1$, and $\varepsilon, \delta \in (0, 1)$ so the feasible policy set is nonempty and all excess-risk bounds are well-defined.

Primary source open-problem statement: "Future work should also study attack type classification, locally hosted models, cascades that reduce the number of LLM calls, and methods that we did not test, such as sequential boosting through prompt changes or an LLM as the combiner."

## Sources

- [ENS-LLM-IDS: Ensembles of Large Language Models for Network Intrusion Detection (arXiv:2612.45647)](https://arxiv.org/abs/2612.45647)
