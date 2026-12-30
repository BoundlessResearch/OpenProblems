# Existence of Critical Optimizers for the Born-Jordan Concentration Problem

## Question

For a signal $f \in L^2(\mathbb{R}^d)$ and parameter $\tau \in (0, 1)$, the $\tau$-Wigner distribution on phase space $\mathbb{R}^{2d} = \mathbb{R}^d_x \times \mathbb{R}^d_\xi$ is defined by

$$W_\tau f(x, \xi) := \int_{\mathbb{R}^d} e^{-2\pi i \xi \cdot y}\, f(x + \tau y)\, \overline{f(x - (1-\tau)y)}\, dy,$$

and the **Born–Jordan distribution** is the Cohen-class average

$$W_{\mathrm{BJ}} f(z) := \int_0^1 W_\tau f(z)\, d\tau, \qquad z = (x, \xi) \in \mathbb{R}^{2d}.$$

Let $d > 2$ be an integer, let $\Omega \subset \mathbb{R}^{2d}$ be a measurable phase-space subset of positive finite Lebesgue measure ($0 < |\Omega| < \infty$), and let

$$p_*(d) := \left(\frac{1}{2} - \frac{1}{d}\right)^{-1} = \frac{2d}{d-2}$$

be the critical concentration exponent (matching the critical Sobolev embedding exponent $2^*$). Yaojun Wang (`arXiv:2609.08922`) proved that the global critical bound $\|W_{\mathrm{BJ}} f\|_{L^{p_*(d)}(\mathbb{R}^{2d})} \le C_d \|f\|_{L^2(\mathbb{R}^d)}^2$ holds, so the critical concentration supremum

$$L_{p_*(d), \Omega} := \sup_{f \in L^2(\mathbb{R}^d) \setminus \{0\}} \frac{\|W_{\mathrm{BJ}} f\|_{L^{p_*(d)}(\Omega)}}{\|f\|_{L^2(\mathbb{R}^d)}^2}$$

is finite. **Open Problem** (Stra, Svela, and Trapasso, `arXiv:2605.10535v2`, Abstract and Section 1.1): Does there exist an extremal signal $f \in L^2(\mathbb{R}^d) \setminus \{0\}$ attaining the supremum $L_{p_*(d), \Omega}$?

> "For the critical exponent in dimension $d>2$, for which Wang has recently shown that the supremum is finite, we prove that the functional is not sequentially weakly upper semicontinuous, showing that the still open question of attainment is nontrivial."
> — Federico Stra, Erling A. T. Svela, and S. Ivan Trapasso, *On the existence of optimizers for nonlinear time-frequency concentration problems: the Born-Jordan distribution* (`arXiv:2605.10535v2`, Abstract; reiterated in Section 1.1: *"The question of critical attainment remains open, seemingly requiring even more sophisticated tools."*)

## Known

- **Dimension $d = 1$:** Stra, Svela, and Trapasso (*J. Math. Pures Appl.* **201**:103919, 2026) proved that for every measurable $\Omega \subset \mathbb{R}^2$ with $0 < |\Omega| < \infty$ and every $p \in [1, \infty)$, the functional $J_{\mathrm{BJ}}^p(f) = \|W_{\mathrm{BJ}} f\|_{L^p(\Omega)}$ is sequentially weakly continuous on $L^2(\mathbb{R})$, so the finite supremum is attained. At $p = p_*(1) = \infty$, the supremum equals $\pi$ and is not attained.
- **Subcritical regime ($d \ge 2$, $1 \le p < p_*(d)$, with $p_*(2) = \infty$):** Using time-frequency profile decomposition and dominated convergence in $\tau$, Stra, Svela, and Trapasso (`arXiv:2605.10535v2`, Subcritical Theorem) prove that $J_{\mathrm{BJ}}^p$ is sequentially weakly continuous on $L^2(\mathbb{R}^d)$, hence finite and attained by an optimizer whenever $0 < |\Omega| < \infty$.
- **Critical $d = 2$ ($p = \infty$) and supercritical $d > 2$ ($p > p_*(d)$):** For any measurable $\Omega \subseteq \mathbb{R}^{2d}$ of positive measure, the supremum is $+\infty$, and the set of signals $f \in L^2(\mathbb{R}^d)$ with $W_{\mathrm{BJ}} f \notin L^p(\Omega)$ is a dense $G_\delta$ subset of $L^2(\mathbb{R}^d)$ (`arXiv:2605.10535v2`).
- **Critical boundedness and continuity from below ($d \ge 3$, $p = p_*(d)$):** Wang (`arXiv:2609.08922`, Theorem 1.1) proved the boundedness of $W_{\mathrm{BJ}} : L^{2, p_*(d)}(\mathbb{R}^d) \times L^{2, p_*(d)}(\mathbb{R}^d) \to L^{p_*(d)}(\mathbb{R}^{2d})$, implying $L_{p_*(d), \Omega} < \infty$ uniformly in $\Omega$. Moreover, for $0 < |\Omega| < \infty$, $\lim_{p \uparrow p_*(d)} L_{p, \Omega} = L_{p_*(d), \Omega}$, while $L_{p_*(d), \Omega}$ remains bounded away from zero uniformly across all positive-measure $\Omega$ (unlike the subcritical regime where $L_{p, \Omega} \to 0$ as $|\Omega| \to 0$).
- **Failure of sequential weak upper semicontinuity:** Combining Wang's endpoint bound with compactness of Born–Jordan operators $\operatorname{Op}_{\mathrm{BJ}}(a)$ for $a \in L^{2d/(d+2)}(\mathbb{R}^{2d})$, Stra, Svela, and Trapasso (`arXiv:2605.10535v2`, Corollary B.2) show that $J_{\mathrm{BJ}}^{p_*(d)}$ is sequentially weakly **lower** semicontinuous on $L^2(\mathbb{R}^d)$. However, using multi-scale Gaussian superpositions concentrating on shrinking neighborhoods of a Lebesgue density point of $\Omega$, they prove (`arXiv:2605.10535v2`, Critical $d > 2$ Theorem) that $J_{\mathrm{BJ}}^{p_*(d)}$ is **not sequentially weakly upper semicontinuous** on $L^2(\mathbb{R}^d)$, showing that attainment cannot follow by direct weak-continuity methods.

In the primary source ([arXiv:2605.10535](https://arxiv.org/abs/2605.10535)), the authors state verbatim: "For the critical exponent in dimension $d>2$, for which Wang has recently shown that the supremum is finite, we prove that the functional is not sequentially weakly upper semicontinuous, showing that the still open question of attainment is nontrivial."

## Sources

- Federico Stra, Erling A. T. Svela, and S. Ivan Trapasso, "On the existence of optimizers for nonlinear time-frequency concentration problems: the Born-Jordan distribution", `arXiv:2605.10535v2` [math.CA], Nov 5, 2026, https://arxiv.org/abs/2605.10535
- Yaojun Wang, "Endpoint bounds for the Born-Jordan distribution", `arXiv:2609.08922` [math.CA], Sep 8, 2026, https://arxiv.org/abs/2609.08922
- Federico Stra, Erling A. T. Svela, and S. Ivan Trapasso, "On the existence of optimizers for nonlinear time-frequency concentration problems: the Wigner distribution", *Journal de Mathématiques Pures et Appliquées* **201**:103919 (2026), `arXiv:2510.18683`, https://arxiv.org/abs/2510.18683
