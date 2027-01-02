# Asymptotically Efficient Streaming Estimation for Nonsmooth Heavy-Tailed Phase Retrieval Without Smooth Localization

## Question

Determine whether a single-pass online / streaming algorithm (using $O(d)$ or $O(d^{2})$ memory without storing all $n$ observations, such as Polyak-Ruppert averaged stochastic proximal-linear or stochastic subgradient/forward-backward updates) can attain the exact limiting covariance $\frac{1}{16 f_{\xi}^{2}(0)} A^{-1}$ of the batch stationary points of the nonsmooth nonconvex LAD phase-retrieval risk under dense, heavy-tailed noise (no noise moments) **without** assuming smooth localization of the solution map -- or establish an information-theoretic or algorithmic obstruction separating streaming and batch efficiency in this nonsmooth nonconvex regime.

## Known

Consider real-valued phase retrieval with dense, heavy-tailed noise: independent observations $(X_{i}, y_{i}) \in \mathbb{R}^{d} \times \mathbb{R}$ ($i = 1, \dots, n$) satisfy
$$y_{i} = \langle X_{i}, \theta^{*} \rangle^{2} + \xi_{i}, \qquad \theta^{*} \in \mathbb{R}^{d} \setminus \{0\},$$
where $X_{i}$ is $\sigma_{X}$-sub-Gaussian (Assumption A2) obeying the directional fourth-moment condition $\mathbb{E}[\langle X, \theta^{*} \rangle^{2} \langle X, u \rangle^{2}] \ge \lambda \sigma_{X}^{4} \|\theta^{*}\|^{2}$ for all $u \in \mathbb{S}^{d-1}$ (Assumption A4), and $\xi_{i}$ is independent of $X_{i}$ with median zero and continuous density $f_{\xi}$ at zero satisfying $f_{\xi}(0) > 0$ -- with **no moment assumptions** on $\xi_{i}$ (allowing Cauchy noise). The signal is identifiable up to sign, $\Theta^{*} = \{\theta^{*}, -\theta^{*}\}$, with error $\operatorname{dist}(\theta, \Theta^{*}) = \min_{s \in \{-1, 1\}} \|\theta - s\theta^{*}\|$.

Using the convex $1$-Lipschitz least absolute deviation (LAD) loss $\Psi(u) = |u|$ (Assumption A1), the empirical risk $F_{n}(\theta) = \frac{1}{n} \sum_{i=1}^{n} |y_{i} - \langle X_{i}, \theta \rangle^{2}|$ is both nonconvex and nonsmooth (weakly convex with parameter $2\|\Sigma_{n}\|_{\mathrm{op}}$, Lemma 2.3), while the centered population risk $F(\theta) = \mathbb{E}[|y - \langle X, \theta \rangle^{2}| - |y - \langle X, \theta^{*} \rangle^{2}|]$ satisfies quadratic growth and strong metric subregularity on the basin $\mathcal{N}_{\mathscr{R}_{0}} = \{\theta : \operatorname{dist}(\theta, \Theta^{*}) \le \mathscr{R}_{0}\|\theta^{*}\|\}$ (Theorem 3.3).

Li, Ruan, and Zhang prove uniform Hausdorff convergence of Clarke subdifferentials (denoted $D_{\mathrm{C}}$) $\mathrm{d}_{\mathrm{H}}(D_{\mathrm{C}} F_{n}(\theta), D_{\mathrm{C}} F(\theta))$ (Theorem 4.2), annular quadratic growth and strong metric subregularity of $F_{n}$ outside radius $r_{n} \asymp \mathscr{K}(n, d)/\|\theta^{*}\|$ (Theorem 4.3), and a uniform asymptotic linear representation (Theorem 4.7) for **all** $\eta_{n}$-stationary points $\mathcal{S}_{n}(\eta_{n}) = \{\theta \in \mathcal{N}_{\mathscr{R}_{0}} : \operatorname{dist}(0, D_{\mathrm{C}} F_{n}(\theta)) \le \eta_{n}\}$ with $\sqrt{n}\eta_{n} \to 0$:
$$\sup_{\theta \in \mathcal{S}_{n}(\eta_{n})} \bigl\|\sqrt{n}(\theta^{+} - \theta^{*}) - H^{-1} Z_{n}\bigr\| \longrightarrow_{P} 0,$$
where $A := \mathbb{E}[\langle X, \theta^{*} \rangle^{2} X X^{\top}]$, $H := 8 f_{\xi}(0) A$, and $Z_{n} := \frac{2}{\sqrt{n}} \sum_{i=1}^{n} \operatorname{sgn}(\xi_{i}) \langle X_{i}, \theta^{*} \rangle X_{i}$, yielding the common limiting Gaussian law
$$\sqrt{n}(\hat{\theta}_{n}^{+} - \theta^{*}) \Longrightarrow N\!\left(0,\, \frac{1}{16 f_{\xi}^{2}(0)} A^{-1}\right)$$
(which equals the inverse Fisher information $\mathcal{I}_{\theta}^{-1}$ under Laplace noise). Their batch algorithm (spectral initialization plus prox-linear updates, Theorem 5.3) requires $O(n)$ memory and full-sample subproblems. By contrast, in stochastic variational inequalities, Davis, Drusvyatskiy, and Jiang (2024) establish asymptotic normality and efficiency of averaged stochastic forward-backward iterates only under a **smooth localization** assumption on the solution map, which fails here because the nonsmoothness lies inside the loss itself and the nonconvex empirical risk has multiple stationary points and zero-residual kinks.

Primary source open-problem quote: > "Whether a streaming method attains the limiting covariance of the stationary points without such a localization is open."

## Sources

- [Robust Phase Retrieval with Heavy-Tailed Noise (arXiv:2612.48858)](https://arxiv.org/abs/2612.48858)
