# Prior-Knowledge-Free and Weakly Communicating Minimax Sample Complexity of Model-Free Average-Reward Q-Learning

## Question

**Original Open Question (Path B)**:
1. Does there exist a **prior-knowledge-free** model-free Q-learning algorithm (requiring no prior upper bound on $t_{\mathrm{avg}}$ or $\mathrm{sp}(Q^{*})$) that achieves the minimax-optimal synchronous sample complexity $\widetilde{O}(|\mathcal{S}||\mathcal{A}|t_{\mathrm{avg}}^{3}\varepsilon^{-2})$ uniformly over all $\varepsilon \in (0, 1]$ and all unichain AMDPs $\mathcal{M} \in \mathfrak{M}_{\mathrm{uni}}(\tau)$?
2. Does the minimax lower bound $\Omega(|\mathcal{S}||\mathcal{A}|\tau^{3}\varepsilon^{-2})$ of `arXiv:2612.46828v1` **Theorem 5** extend to **adaptive** generative sampling designs, and can a model-free Q-learning-type algorithm (using $O(1)$ samples per update) achieve $\widetilde{O}(|\mathcal{S}||\mathcal{A}|\mathrm{sp}(h^{*})^{3}\varepsilon^{-2})$ or $\widetilde{O}(|\mathcal{S}||\mathcal{A}|D^{3}\varepsilon^{-2})$ finite-sample complexity for **weakly communicating** AMDPs without the unichain assumption?

## Known

**Primary Source Anchor**: Zijun Chen (HKUST), Shengbo Wang (Stanford University), Zaiwei Chen (Purdue University), and Nian Si (HKUST), *Minimax-Optimal Average-Reward RL via $\lambda$-Targeted Q-Learning*, `arXiv:2612.46828v1 [cs.LG]`, December 29, 2026 (`https://arxiv.org/html/2612.46828v1`).

**Technical Context and Formal Statement**:
Consider a finite average-reward Markov decision process (AMDP) $\mathcal{M} = (\mathcal{S}, \mathcal{A}, P, r)$ with rewards $r : \mathcal{S} \times \mathcal{A} \times \mathcal{S} \to [0, 1]$ and optimal relative Q-function $Q^{*}$ satisfying $g^{*} \mathbf{1} + Q^{*} = \mathcal{T}(Q^{*})$. Under the unichain assumption (**Assumption 1**), every stationary policy $\pi$ induces a single recurrent class with finite averaging time $t_{\mathrm{avg}}(P_{\pi}) = \inf\{T \ge 1 : \max_{s} d_{\mathrm{TV}}(\frac{1}{T}\sum_{t=0}^{T-1} P_{\pi}^{t}(s, \cdot), \rho_{\pi}) \le 1/4\}$ and uniform bound $t_{\mathrm{avg}} := \sup_{\pi \in \Pi^{\mathrm{S}}} t_{\mathrm{avg}}(P_{\pi}) < \infty$ (**Lemma 1**).

In `arXiv:2612.46828v1`, Chen, Wang, Chen, and Si introduce the $\lambda$-targeted Bellman operator $\mathcal{T}_{\lambda, Q}(U)(s, a) = \mathbb{E}_{s' \sim P(\cdot \mid s, a)}[r(s, a, s') + \lambda V_{Q}(s') + (1 - \lambda) V_{U}(s')]$ and its fixed-point map $\mathcal{B}_{\lambda}(Q)$, proving that whenever $0 < \lambda \le 1/(t_{\mathrm{avg}} + 1)$, $\mathcal{B}_{\lambda}$ contracts the span seminorm $\mathrm{sp}(x) = \max_{i} x_{i} - \min_{i} x_{i}$ by a universal constant $\kappa = 1 - \frac{1}{2e}$ while keeping $Q^{*}$ exact up to a constant shift (**Proposition 1**). Instantiating their outer iteration with variance-reduced synchronous Q-learning (**Algorithm 4**, **Theorem 4**) yields $\mathrm{sp}(\widehat{Q}_{M} - Q^{*}) \le \varepsilon$ with probability at least $1 - \delta$ using
$$\widetilde{O}\!\left(\frac{|\mathcal{S}||\mathcal{A}| t_{\mathrm{avg}}^{3}}{\varepsilon^{2}}\right)$$
samples, matching their nonadaptive generative-model minimax lower bound $\Omega(|\mathcal{S}||\mathcal{A}|\tau^{3}\varepsilon^{-2}\log(1/\delta))$ over $\mathfrak{M}_{\mathrm{uni}}(\tau)$ (**Theorem 5**). In the asynchronous single-trajectory setting (**Algorithm 5**, **Theorem 6**), they obtain $\widetilde{O}(t_{\mathrm{avg}}^{3}\mu_{\wedge}^{-1}\varepsilon^{-2} + t_{\mathrm{avg}} t_{\mathrm{mix}}(P_{\pi_{b}})\mu_{\wedge}^{-1})$.

Three sharp theoretical gaps remain directly outside Theorems 4-6:
1. **Prior-knowledge-free minimax optimality (Section 4.1, Corollary 1 vs. Theorem 4)**: Achieving $\widetilde{O}(|\mathcal{S}||\mathcal{A}|t_{\mathrm{avg}}^{3}\varepsilon^{-2})$ requires setting $\lambda = \Theta(1/t_{\mathrm{avg}})$ using prior knowledge of $t_{\mathrm{avg}}$. Removing this knowledge via $\lambda = \varepsilon^{\zeta/4}$ (**Corollary 1**) degrades the rate to $\widetilde{O}(|\mathcal{S}||\mathcal{A}|\varepsilon^{-(2+\zeta)})$ and holds only for $\varepsilon < (t_{\mathrm{avg}} + 1)^{-4/\zeta}$.
2. **Adaptive generative sampling lower bounds (Section 5.2, Theorem 5)**: **Theorem 5** applies only to deterministic, nonadaptive sample allocations fixed in advance; whether adaptive state-action sampling can reduce the cubic $\tau^{3}$ dependence for estimating $Q^{*}$ (or what the tight asynchronous minimax lower bound is for the $t_{\mathrm{avg}} t_{\mathrm{mix}}(P_{\pi_{b}}) \mu_{\wedge}^{-1}$ burn-in term) is open.
3. **Weakly communicating AMDPs (Section 7, Conclusion)**: Under the weaker weakly communicating assumption, $t_{\mathrm{avg}}$ can be infinite and $Q^{*}$ need not be unique up to a constant shift; existing model-free Q-learning bounds there incur $\widetilde{O}(\varepsilon^{-6})$ (Kar et al. 2026) or exponential dependence on reachability parameters.

## Sources

- [Minimax-Optimal Average-Reward RL via $\lambda$-Targeted Q-Learning (arXiv:2612.46828)](https://arxiv.org/abs/2612.46828)
