# Exact Minimax Worst-Case Risk Ratio Formula for Weighted Data Selection in d-Dimensional Linear Regression Across the Open Budget Regime

## Question

In the weighted data selection problem for linear regression posed by Hanneke, Moran, Shlimovich, and Yehudayoff (COLT 2025), a selector observes a finite dataset $D \subseteq \mathbb{R}^d \times \mathbb{R}$ and retains at most $n$ examples with nonnegative weights, handing the reweighted empirical objective to the minimum-norm empirical risk minimizer; $F_w(d, n)$ denotes the minimax worst-case ratio between the full-data squared loss of the resulting predictor and the optimal full-data loss. While $F_w(d, n) = \infty$ for $n < d$, $F_w(d, d) = d + 1$, and $F_w(d, n) = 1$ for $n \ge 2d$, the intermediate regime $n = d + k$ with $1 \le k \le d - 1$ remained open. Zhang (arXiv:2608.28007v2, Oct 2026) proves $F_w(d, 2d - 1) = 1 + 1/d$ for all $d \ge 1$, computes the exact cells $F_w(3, 4) = 5/3$, $F_w(4, 5) = 2$, and $F_w(4, 6) = 3/2$, and establishes the general lower bound $F_w(d, d + k) \ge 1 + \Gamma_{d, k}$ for an explicit harmonic balanced-partition quantity $\Gamma_{d, k}$ that is tight on orthogonal circuit-block datasets. Prove or disprove Zhang's conjecture for all $d \ge 5$ and $1 \le k \le d - 2$: establish that $F_w(d, d + k) = 1 + \Gamma_{d, k}$ holds throughout the entire open regime, or construct a finite dataset $D \subseteq \mathbb{R}^d \times \mathbb{R}$ forcing a strictly larger worst-case risk ratio.

## Known

Pinning down exact minimax coreset and data-pruning risk ratios for linear regression establishes sharp geometric limits for active data selection and sample-efficient scientific regression.

As stated in the primary source: "All proved values equal 1+\Gamma_{d,k}, and we conjecture that this holds throughout the open regime."

## Sources

- [Exact Risk Ratios for Weighted Data Selection in Linear Regression (arXiv:2608.28007)](https://arxiv.org/abs/2608.28007)
