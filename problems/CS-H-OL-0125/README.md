# Achieving the 0.745 i.i.d. Prophet Inequality Consistency Guarantee via Record-Based Threshold Policies

## Question

In **optimal stopping with a predicted prior**, $n$ values $x_1, \dots, x_n$ are drawn i.i.d. from an unknown distribution $F$, while an online decision maker receives $n$ and a potentially erroneous predicted prior $\tilde{F}$ upfront and wishes to maximize the expected value accepted (`MaxExp`). To balance **consistency** ($\alpha$-competitiveness when $\tilde{F} = F$) against **robustness** ($\beta$-competitiveness under arbitrary misprediction $\tilde{F}$), Bai, Huang, Lee, and Li (`arXiv:2511.03289`, Section 3) study the class of **record-based threshold policies** $\mathcal{A}(\tilde{F}, \theta)$, parameterized by a non-increasing quantile threshold function $\theta : [0, 1] \to [0, 1]$ (with i.i.d. $\mathrm{Unif}[0, 1]$ arrival times or continuous-time limit). Upon observing $x_t$ when no prior value has been accepted, $\mathcal{A}(\tilde{F}, \theta)$ accepts $x_t$ if and only if:
1. $x_t$ is a **record** ($x_t \ge \max_{s < t} x_s$), and
2. $\tilde{F}(x_t) > \theta(t)$.

Whereas optimal full-information i.i.d. prophet inequality policies achieve competitive ratio $\alpha^*_{\mathrm{MaxExp}} \approx 0.745$ (more precisely $\approx 0.74518$–$0.74544$) using threshold-only acceptance rules without a record condition (making them $0$-robust under misprediction), record-based threshold policies enforce the prior-free record constraint needed for robustness. Setting $\beta = 0$ optimizes worst-case consistency within the record-based threshold class via $\theta_n^{\mathrm{exp}}$.

**Open Problem (`arXiv:2511.03289v2`, Section 3.3):** Can one attain the optimal i.i.d. prophet inequality worst-case consistency guarantee ($\alpha^*_{\mathrm{MaxExp}} \approx 0.745$) within the structural class of record-based threshold policies, or must any such record-based threshold policy fall strictly below this benchmark?

## Known

From the source abstract (arXiv:2511.03289):

> "There are two major models of value uncertainty in the optimal stopping literature: the secretary model, which assumes no prior knowledge, and the prophet inequality model, which assumes full information about value distributions."


- **Full-information baselines:** For i.i.d. `MaxExp`, Hill and Kertz (1982), Kertz (1986), and Correa et al. (2017) establish the tight optimal competitive ratio $\alpha^*_{\mathrm{MaxExp}} \approx 0.745$ using non-record threshold rules (which are $0$-robust if $\tilde{F}$ underpredicts the true scale); Dynkin's secretary algorithm is $1/e$-consistent and $1/e$-robust.
- **MaxProb resolved cleanly:** For maximizing the probability of selecting the maximum (`MaxProb`), Bai et al. (`arXiv:2511.03289`, Theorem 2 & Section 3.3) prove that their optimal record-based threshold $\theta_n^{\mathrm{prob}}$ recovers the tight full-information i.i.d. competitive ratio $\alpha^*_{\mathrm{MaxProb}} \approx 0.580$ at $\beta = 0$, while giving an improved consistency-robustness trade-off and proving no algorithm is simultaneously $\alpha^*_{\mathrm{MaxProb}}$-consistent and $1/e$-robust.
- **MaxExp trade-off and gap:** For `MaxExp`, Bai et al. (`arXiv:2511.03289`, Theorem 1) characterize an optimal simultaneous threshold $\theta_n^{\mathrm{exp}}$ improving over linear interpolation and matching concurrent work of Kehne and Kesselheim (2025) on impossibility of simultaneous $\alpha^*_{\mathrm{MaxExp}}$-consistency and $1/e$-robustness; however, because $\theta_n^{\mathrm{exp}}$ restricts acceptance to running records, whether record-based threshold policies can match the $0.745$ benchmark ($\alpha^*_{\mathrm{MaxExp}}$) at $\beta = 0$ remains open (`arXiv:2511.03289`, Section 3.3).

## Sources

- Tian Bai, Zhiyi Huang, Chui Shan Lee, and Dongchen Li, "Optimal Stopping with a Predicted Prior", [arXiv:2511.03289](https://arxiv.org/abs/2511.03289), v2 Feb 28, 2026, Sections 1, 2, and 3.3.
- Jose Correa, Patricio Foncea, Ruben Hoeksma, Tim Oosterwijk, and Tjark Vredeveld, "Posted Price Mechanisms for a Random Stream of Customers", *EC 2017 / Math. Oper. Res.* (2021).
