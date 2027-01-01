# Optimal Experimental Design and Sample Complexity for Multi-Budget Mixed-Precision Allocation Calibration in On-Device Vision-Language-Action Systems

## Question

Let a layered neural policy have $L \ge 1$ quantizable layers with parameter counts $w_1, \dots, w_L \in \mathbb{N}_{\ge 1}$ and allowed bit-widths $\mathcal{B} = \{b_1, \dots, b_r\} \subset \mathbb{N}_{\ge 2}$ ($r \ge 2$). A mixed-precision configuration is a vector $c \in \mathcal{B}^L$ with memory footprint $M(c) = \sum_{\ell=1}^L w_\ell c_\ell$ and first-order layer-error proxy
$$
E(c) = \sum_{\ell=1}^L s_\ell \, \psi_\ell(c_\ell),
$$
where $s_\ell > 0$ are known layer sensitivities and $\psi_\ell(b)$ are known quantization distortion factors. Let $\mathcal{C}^* = \{c^*(B) : B \in \mathcal{G}\}$ be the finite Pareto family of budget-optimal allocations across a grid $\mathcal{G}$ of memory budgets ($|\mathcal{C}^*| = N \ge 2$), and let $S : \mathcal{C}^* \to [0, 1]$ be the unknown monotone-or-Lipschitz closed-loop task success rate satisfying $|S(c) - g_{\theta}(E(c), M(c))| \le \eta$ for an unknown parameter $\theta \in \Theta$ in a parametric/RKHS response family $\mathcal{H}$ with noise floor $\eta \ge 0$.

**Open Problem.** Given a calibration evaluation budget $k \in \{1, \dots, N-1\}$ (representing expensive closed-loop robotic rollouts) and an accuracy tolerance $\varepsilon > 0$ and coverage fraction $1 - \delta \in (0, 1)$:
1. **Optimal Subset Selection:** Characterize the minimax-optimal calibration subset $K^* \subset \mathcal{C}^*$ ($|K^*| = k$) and estimator $\widehat{S}_{K^*}$ that minimizes the worst-case $(1-\delta)$-quantile prediction error
   $$
   \inf_{|K| = k} \inf_{\widehat{S}_K} \sup_{S \in \mathcal{H}} \; \mathrm{Quantile}_{1-\delta}\Big(\{|\widehat{S}_K(c) - S(c)| : c \in \mathcal{C}^* \setminus K\}\Big).
   $$
2. **Sample Complexity Threshold:** Determine the exact minimum number of calibration rollouts $k^*(\varepsilon, \delta; L, \mathcal{H})$ required to guarantee $|\widehat{S}_K(c) - S(c)| \le \varepsilon$ on at least a $(1-\delta)$-fraction of $\mathcal{C}^* \setminus K$, and determine whether deterministic $D$-optimal / leverage-score selection over $(E(c), M(c))$ achieves this threshold within a constant factor.

## Known

Software-defined mobile robots and embedded autonomous platforms dynamically adjust the memory budget $B \in [B_{\min}, B_{\max}]$ available to an on-device vision-language-action (VLA) policy while requiring invariant inference latency. Yun, Hong, and Kim (2026) co-design mixed-precision layer bit allocation and a constant-latency on-device runtime, reserving higher precision for layers with the largest first-order contribution to action-chunk execution error. Crucially, they observe empirically that calibrating a surrogate predictor using only the full-precision model plus five carefully chosen mixed-precision configurations predicts the task success rate of roughly three-quarters of all remaining budget configurations within $5$ percentage points, yet how to mathematically select those calibration configurations to guarantee worst-case prediction accuracy across the entire memory-budget frontier remains open.

- **Non-Linear Action-Chunk Saturation:** Closed-loop robotic task success $S(c)$ exhibits sharp threshold drops as quantization noise crosses control-stability margins, violating simple linear-in-$E(c)$ models near the low-budget cliff.
- **Degenerate Guards:** Require $L \ge 1$, $w_\ell \ge 1$, $r \ge 2$, $N \ge 2$, $1 \le k < N$, and $\varepsilon > \eta \ge 0$ so the minimax objective and quantile are well-defined.

Primary source open-problem statement: "The selection of these configurations is left for future work."

## Sources

- [A Budget-Adaptive Deployment Framework for On-Device Vision-Language-Action Models with Mixed Precision (arXiv:2612.49644)](https://arxiv.org/abs/2612.49644)
