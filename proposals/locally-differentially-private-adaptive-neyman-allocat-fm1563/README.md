# Locally Differentially Private Adaptive Neyman Allocation with Sublinear Regret in Sequential Experiments

## Question

Consider a design-based finite-population sequential experiment over $T$ units with fixed bounded potential outcomes $(y_{t}(1), y_{t}(0))$ and average treatment effect $\tau = T^{-1} \sum_{t=1}^{T} (y_{t}(1) - y_{t}(0))$. At step $t \in \{1, \dots, T\}$, unit $t$ receives treatment $Z_{t} \sim \mathrm{Bernoulli}(P_{t})$ with adaptive allocation probability $P_{t} \in [h_{t}^{-1}, 1 - h_{t}^{-1}]$ chosen from the history prior to $t$, and reveals $Y_{t} = Z_{t} y_{t}(1) + (1 - Z_{t}) y_{t}(0)$. Letting $f_{t}(p) = y_{t}(1)^{2}/p + y_{t}(0)^{2}/(1 - p)$ and defining the Neyman regret
$$\mathcal{R}_{T} = \sum_{t=1}^{T} f_{t}(P_{t}) - \min_{p \in (0, 1)} \sum_{t=1}^{T} f_{t}(p),$$
the Horvitz-Thompson / inverse-probability-weighted estimator $\widehat{\tau}_{T}$ satisfies the exact variance decomposition
$$T \cdot \mathrm{Var}(\widehat{\tau}_{T}) = \varsigma_{*}^{2} + \frac{\mathbb{E}(\mathcal{R}_{T})}{T},$$
so asymptotic Neyman variance optimality $T \cdot \mathrm{Var}(\widehat{\tau}_{T}) \to \varsigma_{*}^{2}$ is equivalent to sublinear expected regret $\mathbb{E}(\mathcal{R}_{T}) = o(T)$.

In `arXiv:2612.46313v1`, Zhou, Wang, Qiao, and Li design a central differentially private (CDP) adaptive Neyman allocation procedure. By perturbing the stochastic gradient $G_{t}$ (and incremental Gram/IPW statistics in the covariate-adjusted setting) with Laplace noise and leveraging parallel composition across disjoint units, Proposition 1 proves that the entire adaptive allocation sequence satisfies a horizon-independent privacy budget $\varepsilon_{\mathrm{adapt}}$. Without covariates, Theorem 1 achieves expected Neyman regret $\mathbb{E}(\mathcal{R}_{T}) = O(h_{T}^{5} \log T + h_{T}^{6} \log T / \varepsilon_{G}^{2}) = \widetilde{O}(\log T)$, and with regression adjustment, Theorem 2 achieves $\widetilde{O}(\sqrt{T})$ regret, attaining asymptotic Neyman optimality (Corollary 1) and asymptotic normality (Theorem 3).

By contrast, the naive local perturbation baseline analyzed in Section 2.5 and Table 2 (applying randomized response to $Z_{t}$ and Laplace noise to $Y_{t}$ before leaving the user) induces a biased stochastic gradient whose expected Neyman regret scales as
$$O\left(h_{T}^{5} \log T + \frac{h_{T}^{6} \log T (1 + \varepsilon_{G}^{-4})}{1 + \exp(\varepsilon_{G}/2)} + \frac{h_{T}^{3} T}{\varepsilon_{G}^{2}}\right),$$
which is linear in $T$ for any fixed constant local privacy budget $\varepsilon_{G} = \Theta(1)$ and requires $\varepsilon_{G} \gg h_{T}^{3/2}$ to achieve sublinear regret.

**Open Question (Section 6, Discussion)**:
Extend differentially private adaptive Neyman allocation from the central differential privacy (CDP) model to the local differential privacy (LDP) model: for a fixed constant local privacy parameter $\varepsilon > 0$ (independent of $T$), either construct a sequentially interactive $\varepsilon$-LDP adaptive allocation design and private estimator that achieves sublinear Neyman regret $\mathbb{E}(\mathcal{R}_{T}) = o(T)$ (and asymptotic Neyman variance optimality with or without covariates), or establish a minimax lower bound proving that $\Omega(T / \varepsilon^{2})$ Neyman regret is unavoidable under $\varepsilon$-LDP.

**Verbatim Open-Problem Quote (Section 6, Discussion)**:
> "First, extending the proposed adaptive design from the CDP model to the local differential privacy (LDP) model (Ohnishi and Awan, 2025) remains open."

**Honest Prose Fallback Rationale (`lean = no`)**:
Mathlib v4.36.0 lacks formal local differential privacy interactive protocol frameworks, design-based finite-population causal inference, sequential adaptive Neyman allocation martingale central limit theorems, and minimax regret lower-bound infrastructure needed to formalize this problem faithfully without stubs.

## Known

Consider a design-based finite-population sequential experiment over $T$ units with fixed bounded potential outcomes $(y_{t}(1), y_{t}(0))$ and average treatment effect $\tau = T^{-1} \sum_{t=1}^{T} (y_{t}(1) - y_{t}(0))$. At step $t \in \{1, \dots, T\}$, unit $t$ receives treatment $Z_{t} \sim \mathrm{Bernoulli}(P_{t})$ with adaptive allocation probability $P_{t} \in [h_{t}^{-1}, 1 - h_{t}^{-1}]$ chosen from the history prior to $t$, and reveals $Y_{t} = Z_{t} y_{t}(1) + (1 - Z_{t}) y_{t}(0)$. Letting $f_{t}(p) = y_{t}(1)^{2}/p + y_{t}(0)^{2}/(1 - p)$ and defining the Neyman regret
$$\mathcal{R}_{T} = \sum_{t=1}^{T} f_{t}(P_{t}) - \min_{p \in (0, 1)} \sum_{t=1}^{T} f_{t}(p),$$
the Horvitz-Thompson / inverse-probability-weighted estimator $\widehat{\tau}_{T}$ satisfies the exact variance decomposition
$$T \cdot \mathrm{Var}(\widehat{\tau}_{T}) = \varsigma_{*}^{2} + \frac{\mathbb{E}(\mathcal{R}_{T})}{T},$$
so asymptotic Neyman variance optimality $T \cdot \mathrm{Var}(\widehat{\tau}_{T}) \to \varsigma_{*}^{2}$ is equivalent to sublinear expected regret $\mathbb{E}(\mathcal{R}_{T}) = o(T)$.

In `arXiv:2612.46313v1`, Zhou, Wang, Qiao, and Li design a central differentially private (CDP) adaptive Neyman allocation procedure. By perturbing the stochastic gradient $G_{t}$ (and incremental Gram/IPW statistics in the covariate-adjusted setting) with Laplace noise and leveraging parallel composition across disjoint units, Proposition 1 proves that the entire adaptive allocation sequence satisfies a horizon-independent privacy budget $\varepsilon_{\mathrm{adapt}}$. Without covariates, Theorem 1 achieves expected Neyman regret $\mathbb{E}(\mathcal{R}_{T}) = O(h_{T}^{5} \log T + h_{T}^{6} \log T / \varepsilon_{G}^{2}) = \widetilde{O}(\log T)$, and with regression adjustment, Theorem 2 achieves $\widetilde{O}(\sqrt{T})$ regret, attaining asymptotic Neyman optimality (Corollary 1) and asymptotic normality (Theorem 3).

By contrast, the naive local perturbation baseline analyzed in Section 2.5 and Table 2 (applying randomized response to $Z_{t}$ and Laplace noise to $Y_{t}$ before leaving the user) induces a biased stochastic gradient whose expected Neyman regret scales as
$$O\left(h_{T}^{5} \log T + \frac{h_{T}^{6} \log T (1 + \varepsilon_{G}^{-4})}{1 + \exp(\varepsilon_{G}/2)} + \frac{h_{T}^{3} T}{\varepsilon_{G}^{2}}\right),$$
which is linear in $T$ for any fixed constant local privacy budget $\varepsilon_{G} = \Theta(1)$ and requires $\varepsilon_{G} \gg h_{T}^{3/2}$ to achieve sublinear regret.

**Open Question (Section 6, Discussion)**:
Extend differentially private adaptive Neyman allocation from the central differential privacy (CDP) model to the local differential privacy (LDP) model: for a fixed constant local privacy parameter $\varepsilon > 0$ (independent of $T$), either construct a sequentially interactive $\varepsilon$-LDP adaptive allocation design and private estimator that achieves sublinear Neyman regret $\mathbb{E}(\mathcal{R}_{T}) = o(T)$ (and asymptotic Neyman variance optimality with or without covariates), or establish a minimax lower bound proving that $\Omega(T / \varepsilon^{2})$ Neyman regret is unavoidable under $\varepsilon$-LDP.

**Verbatim Open-Problem Quote (Section 6, Discussion)**:
> "First, extending the proposed adaptive design from the CDP model to the local differential privacy (LDP) model (Ohnishi and Awan, 2025) remains open."

**Honest Prose Fallback Rationale (`lean = no`)**:
Mathlib v4.36.0 lacks formal local differential privacy interactive protocol frameworks, design-based finite-population causal inference, sequential adaptive Neyman allocation martingale central limit theorems, and minimax regret lower-bound infrastructure needed to formalize this problem faithfully without stubs.

## Sources

- [Differentially Private Adaptive Neyman Allocation for Sequential Experiments (arXiv:2612.46313)](https://arxiv.org/abs/2612.46313)
