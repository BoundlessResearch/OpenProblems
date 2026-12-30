# Critical-Exponent Riesz and Reverse Riesz Inequalities for Super-Riesz Transforms on D-Dimensional Vicsek Graphs

## Question

Let $(G, \mu)$ be an infinite, connected, locally finite weighted tree with symmetric edge weights $\mu_{xy} \ge 0$, vertex measure $m(x) = \sum_{y \in G} \mu_{xy}$, discrete gradient
$$|\nabla f|(x) := \left(\frac{1}{m(x)} \sum_{y \sim x} \mu_{xy} |f(y) - f(x)|^2\right)^{1/2},$$
Markov operator $Pf(x) = \frac{1}{m(x)} \sum_{y \sim x} \mu_{xy} f(y)$, and nonnegative Laplacian $\Delta = I - P$. Following Definition 2.8 of `arXiv:2606.05475v2`, for a real dimension $D \ge 1$, $(G, \mu)$ is a **$D$-dimensional Vicsek graph** if it is a tree satisfying:
1. Ahlfors $D$-regularity $(\mathrm{AR})_D$: $C^{-1} r^D \le m(B(x, r)) \le C r^D$ for all $x \in G$ and $r \ge 1$;
2. the uniform lower-bound condition $(\mathrm{LB})$: $(x, x) \in E_G$ for all $x \in G$ and $\mu_{xy} \ge \alpha m(x)$ for all $(x, y) \in E_G$;
3. the sub-Gaussian upper heat-kernel bound $(\mathrm{UE})_{D+1}$: $p_n(x, y) \le C n^{-D/(D+1)} \exp\!\left(-c \left(\frac{d(x, y)^{D+1}}{n}\right)^{1/D}\right)$ for all $n \ge 1$ and $x, y \in G$.

For $p \in (1, \infty)$, define the critical exponent
$$\gamma^*(p) := \frac{1}{D + 1} + \frac{D - 1}{D + 1}\,\frac{1}{p}.$$
At the critical exponent $\gamma = \gamma^*(p)$, does the Riesz-like inequality $(R_{p, \gamma^*(p)})$
$$\|\nabla f\|_{L^p(G)} \le C \|\Delta^{\gamma^*(p)} f\|_{L^p(G)} \qquad \text{for all compactly supported } f : G \to \mathbb{R}$$
hold on $(G, \mu)$ (and, equivalently or symmetrically by duality since $1 - \gamma^*(p) = \gamma^*(p')$, does the reverse Riesz inequality $(RR_{p, \gamma^*(p)})$, namely $\|\Delta^{\gamma^*(p)} f\|_{L^p(G)} \le C \|\nabla f\|_{L^p(G)}$, hold)?

*Primary source quote (`arXiv:2606.05475v2`, Abstract):*
> "Thus, the validity of the inequality remains open only at the critical exponent $\gamma=\gamma^*(p)$."

*Next sentence (`arXiv:2606.05475v2`, Abstract):*
> "This provides the first example of an $L^p$-bounded ``super-Riesz transform'', namely an operator of the form $\nabla \Delta^{-\gamma}$ with $\gamma$ strictly larger than the Euclidean threshold $\frac12$."

## Known

- **Non-critical exponents completely classified (`arXiv:2606.05475v2`, Theorem 1.3):** On every $D$-dimensional Vicsek graph $(G, \mu)$ ($D \ge 1$) and for every $p \in (1, \infty)$:
  - If $0 < \gamma < \gamma^*(p)$, then $(R_{p,\gamma})$ holds and $(RR_{p,\gamma})$ fails. In particular, when $p < 2$ and $D > 1$, $\gamma^*(p) > \frac{1}{2}$, yielding the first $L^p$-bounded super-Riesz transforms $\nabla \Delta^{-\gamma}$ with $\gamma > \frac{1}{2}$ on non-compact spaces.
  - If $\gamma^*(p) < \gamma < 1$, then $(RR_{p,\gamma})$ holds (proving Devyver and Russ's discrete-analogue conjecture in the challenging regime $\gamma < \frac{1}{2}$ when $p > 2$) and $(R_{p,\gamma})$ fails.
- **Classical $\gamma = 1/2$ case:** Chen, Coulhon, Feneuil, and Russ (2017) proved that on Vicsek graphs, $(R_{p, 1/2})$ holds iff $p \in (1, 2]$ and $(RR_{p, 1/2})$ holds iff $p \in [2, \infty)$; note that $\gamma^*(2) = \frac{1}{2}$.
- **Related 2026 work on trees and Vicsek graphs:**
  - Patricia Alonso Ruiz, Fabrice Baudoin, and Li Chen (`arXiv:2611.34017v1`, Nov 2026, Example 8.3) established critical-exponent weak monotonicity and Besov/pseudo-Poincaré bounds on planar Vicsek graphs ($D = \log 5 / \log 3$, $d_w = D + 1$) at $\alpha_p^H = \gamma^*(p)$, explicitly citing Feneuil `[25]` without resolving $(R_{p, \gamma^*(p)})$ or $(RR_{p, \gamma^*(p)})$.
  - Fabrice Baudoin, Aobo Chen, and Li Chen (`arXiv:2609.33858v2`, Dec 2026) analyzed heat-regularized operators $(-\Delta)^\gamma P_1$ on **continuous** Ahlfors regular real trees $(X, d, m)$ (where reference measure $m$ and length measure $\nu$ may be mutually singular), proving weak $L^p$ reverse bounds and failure of strong $L^p$ reverse bounds at $\gamma^*(p)$ for $p \neq 2$ in that continuous singular-measure framework; this does not resolve the unregularized discrete graph inequalities $(R_{p, \gamma^*(p)})$ and $(RR_{p, \gamma^*(p)})$ on Vicsek graphs.

In the primary source ([arXiv:2606.05475](https://arxiv.org/abs/2606.05475)), the authors state verbatim: "Thus, the validity of the inequality remains open only at the critical exponent $\gamma=\gamma^*(p)$."

## Sources

- Joseph Feneuil, *Reverse inequalities for super-Riesz transforms on graphs with a slow diffusion*, `arXiv:2606.05475v2` [math.FA], submitted 3 Jun 2026, revised 21 Jun 2026: https://arxiv.org/abs/2606.05475
- Patricia Alonso Ruiz, Fabrice Baudoin, and Li Chen, *Weak monotonicity, Critical exponents, and Gagliardo-Nirenberg inequalities on weighted graphs*, `arXiv:2611.34017v1` [math.PR], 25 Nov 2026: https://arxiv.org/abs/2611.34017
- Fabrice Baudoin, Aobo Chen, and Li Chen, *Riesz transform on Ahlfors regular metric trees*, `arXiv:2609.33858v2` [math.FA], submitted 27 Sep 2026, revised 1 Dec 2026: https://arxiv.org/abs/2609.33858
- Baptiste Devyver and Emmanuel Russ, *Reverse inequality for quasi-Riesz transforms on cable systems*, J. Geom. Anal. 36 (2026), Paper No. 2 (`arXiv:2403.02779v1`): https://arxiv.org/abs/2403.02779
