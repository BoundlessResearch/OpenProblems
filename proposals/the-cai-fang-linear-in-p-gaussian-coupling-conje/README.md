# The Cai-Fang Linear-in-p Gaussian Coupling Conjecture for Multivariate Self-Normalized Sums

## Question

Let $X_1, \dots, X_n$ be independent centered random vectors in $\mathbb{R}^d$ ($n, d \ge 1$) with finite third moments ($\mathbb{E}|X_i|^3 < \infty$), and form the multivariate self-normalized sum
$$S_n = \sum_{i=1}^n X_i, \qquad V_n = \sum_{i=1}^n X_i X_i^\top, \qquad T_n = (V_n^\dagger)^{1/2} S_n,$$
where $V_n^\dagger$ denotes the Moore–Penrose generalized inverse of $V_n$. Assume that the average covariance matrix $\bar{\Sigma}_n = \frac{1}{n}\sum_{i=1}^n \operatorname{Cov}(X_i)$ is strictly positive definite, and define the third-moment Lyapunov parameter
$$\beta = \frac{1}{n}\sum_{i=1}^n \mathbb{E}\bigl|\bar{\Sigma}_n^{-1/2} X_i\bigr|^3.$$

**Open Conjecture (`arXiv:2612.12753v1`, Conjecture 1.1):** Do there exist universal absolute constants $C, c > 0$ (independent of $n$, $d$, $p$, and the laws of $X_1, \dots, X_n$) such that, for every $1 \le p \le c n / \beta^2$, one can couple a copy $T_n^{(p)}$ of $T_n$ with a standard Gaussian vector $Z_p \sim N(0, I_d)$ and find an event $\mathcal{E}_p$ satisfying
$$1 - \mathbb{P}(\mathcal{E}_p) \le C\exp\{-c n / \beta^2\} \qquad\text{and}\qquad \bigl\|(T_n^{(p)} - Z_p)\mathbf{1}_{\mathcal{E}_p}\bigr\|_{L^p} \le \frac{C p \beta}{\sqrt{n}}\,?$$

## Known

From the source abstract (arXiv:2612.12753):

> "In the (multivariate) central limit theorem for standardized sums, it is known that the optimal $O(n^{-1/2})$ rate in $p$-Wasserstein distance, $p \geq 1$, is attainable if the summands have finite $(p+2)$th moments, which is also necessary in general."


- For ordinary standardized sums $W_n = n^{-1/2}\sum_{i=1}^n X_i$, achieving the optimal $O(n^{-1/2})$ rate in $p$-Wasserstein distance requires finite $(p+2)$th absolute moments (Rio 2009, Bobkov 2018, Bonis 2020, Fang et al. 2026).
- In `arXiv:2612.12753v1` (Theorem 1.1 and Remark 1.1), Zhi-Jun Cai and Xiao Fang proved that for the multivariate self-normalized vector $T_n$, finite third moments already suffice to attain $\mathcal{W}_p(\mathcal{L}(T_n), N(0, I_d)) \le C_p \beta / \sqrt{n} + C_p \sqrt{n}\exp\{-c_p n / \beta^2\}$ whenever $\beta \le c_p\sqrt{n}$ (as well as the corresponding event-restricted coupling bound), for every fixed $p \ge 1$—with unspecified $p$-dependent constants $C_p, c_p > 0$. By contrast, Remark 1.2 shows that the Studentized vector $H_n = (M_n^\dagger)^{1/2} S_n$ underlying Hotelling's $T^2$-statistic can have infinite moments of all positive orders even for bounded i.i.d. observations.
- As Cai and Fang prove in Section 4 (Remark 1.3, Eq. 1.10), resolving Conjecture 1.1 with linear-in-$p$ coupling error up to $p \le c n / \beta^2$ immediately yields dimension-explicit Cramér-type moderate deviation bounds for $|T_n|$ and Hotelling's $T^2$-statistic over the optimal range $\beta(1 + x)^3 / \sqrt{n} \le c$:
  $$\left|\frac{\mathbb{P}(|T_n| > x)}{\mathbb{P}(|Z| > x)} - 1\right| \le \frac{C\beta}{\sqrt{n}}(1+x)\left\{\log\left(\frac{e\sqrt{n}}{\beta}\right) + (1+x)^2\right\}, \qquad Z \sim N(0, I_d),$$
  recovering the fixed-dimension moderate deviation range of Liu et al. (2026) while making the dependence on $d$ explicit via $\beta$.
- Recent 2025–2026 works establish scalar 1D $W_p$ bounds with $p$-dependent constants (`arXiv:2612.11846v1`), coordinatewise hyperrectangle Berry–Esseen approximations (`arXiv:2611.31060v1`), and Euclidean-norm moderate deviations for Hotelling's $T^2$ (`arXiv:2611.05822`, `arXiv:2611.08074`), leaving the multivariate linear-in-$p$ coupling conjecture open.

## Sources

- Zhi-Jun Cai and Xiao Fang (2026), *Third-moment $p$-Wasserstein bounds for self-normalized central limit theorems* ([arXiv:2612.12753v1](https://arxiv.org/abs/2612.12753)), Section 1 (Theorem 1.1, Remarks 1.1–1.3, Conjecture 1.1) and Section 4.
- Xiao Fang and Yuta Koike (2023), *From $p$-Wasserstein bounds to moderate deviations*, Electronic Journal of Probability 28, 1–52.
- Song-Hao Liu, Qi-Man Shao, Hao Shi, and Jing-Yu Xu (2026), *Sharp moderate deviations and uniform Berry–Esseen bounds for Hotelling's $T^2$-statistic via Stein's method* ([arXiv:2611.08074](https://arxiv.org/abs/2611.08074)).
