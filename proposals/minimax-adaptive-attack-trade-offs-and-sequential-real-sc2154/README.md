# Minimax Adaptive-Attack Trade-Offs and Sequential Realized-FPR Inflation Detection Bounds for Per-Group Thresholded Prompt-Injection Detectors

## Question

Let $\mathcal{X}$ be an input space partitioned into $G \ge 2$ disjoint groups $\mathcal{G} = \{1, \dots, G\}$ with benign group distributions $P_g$ and benign group reference samples $S_g = \{x_{g,1}, \dots, x_{g,n_g}\} \stackrel{\mathrm{i.i.d.}}{\sim} P_g$ ($n_g \ge 1$). Let $f : \mathcal{X} \to \mathbb{R}$ be a detector score function and $\alpha \in (0, 1)$ be the target FPR budget. A threshold-calibration rule $\mathcal{R}$ maps $(S_1, \dots, S_G)$ (possibly contaminated by at most $k \ge 0$ attacker-inserted benign reference items per group) to group thresholds $\boldsymbol{\tau} = (\tau_1, \dots, \tau_G) \in \mathbb{R}^G$ satisfying the benign FPR constraint $\mathbb{P}_{x \sim P_g}(f(x) > \tau_g) \le \alpha$ (or pooled constraint $\sum_g w_g \mathbb{P}_{P_g}(f(x) > \tau_g) \le \alpha$).

An **adaptive attacker** with attack budget $\mathcal{A}_g(x_0)$ in group $g$ (representing semantically valid prompt-injection realizations in format/channel $g$) chooses both the target group $g^* \in \mathcal{G}$ and an optimized payload $x_{\mathrm{adv}} \in \mathcal{A}_{g^*}(x_0)$ to minimize detection probability $\mathbb{P}(f(x_{\mathrm{adv}}) > \tau_{g^*})$.

**Open Problem (Two-Part Minimax & Sequential Detection Characterization).**
1. **Adaptive-Attack Minimax Comparison of Calibration Rules:** Characterize the exact worst-case detection loss
   $$
   L(\mathcal{R}; f, k, \alpha) := \sup_{g \in \mathcal{G},\; x_{\mathrm{adv}} \in \mathcal{A}_g} \mathbb{P}\big(f(x_{\mathrm{adv}}) \le \tau_g(\mathcal{R}, k)\big)
   $$
   comparing global pooling, per-group quantile calibration, and $r$-reserved-slot rules when $x_{\mathrm{adv}}$ is adaptively optimized against $f$. Specifically, under what distributional separation conditions on $(P_g, \mathcal{A}_g)$ does global thresholding strictly dominate per-group thresholding under adaptive attacks?
2. **Sample Complexity of Realized-FPR Inflation Detection:** Suppose an attacker inflates $\tau_g$ by inserting $k \ge 1$ high-scoring benign items into $S_g$, shifting the true benign FPR of group $g$ from $\alpha$ down to $\alpha' < \alpha$ (or shifting the benign alert stream under a monitoring window of $T$ benign observations in group $g$). Determine the minimax-optimal sequential stopping time $T^*(\alpha, \alpha', \delta)$ (with false-alarm probability $\le \delta$) to detect threshold inflation across all $G$ groups simultaneously, and characterize when inflation is statistically indistinguishable from benign group-traffic drift before an adaptive evasion succeeds.

## Known

Prompt-injection detectors calibrated to a fixed false-positive rate (FPR) $\alpha \in (0, 1)$ on a pooled benign reference set often spend their FPR budget unevenly across benign subgroups (e.g., input channels or text formats such as Base64, code fences, or structured tool outputs). Splitting the calibration into per-group thresholds $\tau_g$ restores subgroup FPR control, but Shire and Kim (2026) demonstrate that when an attacker can choose the group $g \in \mathcal{G}$ (e.g., by wrapping an injection in a high-threshold format) and/or poison the benign calibration reference set with $k$ benign high-scoring texts, per-group thresholding can severely degrade detection rate (TPR) compared to global or reserved-slot rules.

Shire and Kim evaluate fixed published attacks and static threshold calibration rules across seven classifiers and one generative guard, explicitly leaving two theoretical and operational security questions open: (1) how global, per-group, and reserved-slot thresholding rules compare under **adaptive** attacks optimized directly against the detector score function $f$, and (2) whether online sequential monitoring of each group's realized FPR can reliably detect threshold inflation before significant evasion occurs.

- **Small-Group Calibration Variance:** When $n_g \alpha < 1$, empirical quantile thresholds are dominated by extreme order statistics, allowing $k = O(1)$ benign reference insertions to push $\tau_g$ to the maximum benign score while leaving the realized FPR shift $|\alpha - \alpha'| = O(1/n_g)$ below sequential detection power.
- **Degenerate Guards:** Require $G \ge 2$, $n_g \ge 1$, $\alpha \in (0, 1)$, $\delta \in (0, 1)$, and non-empty attack sets $\mathcal{A}_g$ so all quantiles and stopping-time bounds are well-defined.

Primary source open-problem statement: "Two questions remain: how the rules compare when attacks are optimized against the detector, and whether monitoring the realized FPR of each group exposes inflation."

## Sources

- [The Cost of Per-Group Thresholds for Prompt-Injection Detectors When the Attacker Chooses the Group (arXiv:2612.43617)](https://arxiv.org/abs/2612.43617)
