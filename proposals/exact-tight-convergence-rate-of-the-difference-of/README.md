# Exact Tight Convergence Rate of the Difference-of-Convex Algorithm in the Nonconvex-Nonconcave Regime

## Question

Consider minimizing $F(x) = f_1(x) - f_2(x)$ on $\mathbb{R}^d$ with $f_1 \in \mathcal{F}_{\mu_1, L_1}$ and $f_2 \in \mathcal{F}_{\mu_2, L_2}$ satisfying $0 \le \mu_1 < L_1 \le \infty$, $\mu_1 + \mu_2 > 0$, and $L_2 + \mu_2 > 0$, where $x^{k+1} \in \partial f_1^*(\partial f_2(x^k))$ are $N + 1 \ge 2$ iterations of the Difference-of-Convex Algorithm (DCA) starting from $x^0$.

In the nonconvex-nonconcave regime $\mu_2 < 0 < \mu_1 < L_2$ (with $L_2 + \mu_2 > 0$), does the minimum squared gradient-mapping step always satisfy the exact bound conjectured in Equation (9) of Rotaru, Patrinos, and Glineur (`arXiv:2506.01791v2`, Section 3.2, Conjecture 1):
$$\frac{\mu_1}{2} \min_{0 \le k \le N} \|x^k - x^{k+1}\|^2 \le \frac{F(x^0) - F(x^{N+1})}{1 + \frac{\mu_2}{\mu_1} + \min\!\left\{P_N\!\left(\frac{L_2}{\mu_1}, \frac{\mu_2}{\mu_1}\right),\, E_N\!\left(\frac{\mu_2}{\mu_1}\right)\right\}},$$
where $E_k(z) := \sum_{j=1}^{2k} z^{-j}$ (with $E_0(z) = 0$) and
$$P_N(\eta, \rho) := \frac{(1 + \eta)(1 + \rho)}{\eta + \rho} \left( N + \frac{(1 - \eta)(1 - \rho)}{\eta - \rho} \sum_{k=0}^N \max\!\bigl\{0,\, E_k(\eta) - E_k(\rho)\bigr\} \right)?$$

## Known

- In Theorem 1 (Table 1) of Rotaru, Patrinos, and Glineur (`arXiv:2506.01791v2`), sublinear rates are derived across six curvature regimes $p_1, \dots, p_6$ covering $\mu_1 + \mu_2 > 0$; regimes $p_1, p_2, p_3$ (covering convex $f_1, f_2$ and weakly convex $f_2$ with $\mu_2 \ge \frac{-L_2 \mu_1}{L_2 + \mu_1}$) are tight for all $N \ge 1$.
- For $N = 1$, Equation (9) recovers regimes $p_3$ and $p_5$ exactly, and is independent of the upper smoothness constant $L_1$ (thus applying even for nonsmooth $f_1$ with $L_1 = \infty$).
- Theorem 4 of `arXiv:2506.01791v2` proves the tight rate $1 + \frac{\mu_2}{\mu_1} + E_N(\frac{\mu_2}{\mu_1})$ when $L_2 + \mu_2 \le 0$, and Theorem 3 proves the strongly convex regime $p_4$ ($L_2 \le \mu_1$, $\mu_2 \ge \frac{-L_2 \mu_1}{L_2 + \mu_1}$). The remaining threshold $L_2 + \mu_2 > 0$ in Conjecture 1 (including Equation (9), as well as its companion strongly convex Equation (10) and strongly concave Equation (11) branches) is verified numerically via performance estimation (PEP) for finite $N$ but remains open in general.
- A December 2026 counterexample report (He, Zenodo `10.5281/zenodo.24805641`) addresses the eight-regime best-gradient-residual conjectures ($\mu_1 < 0$) from the authors' earlier paper `arXiv:2403.16864v1`, leaving the six-regime gradient-mapping Conjecture 1 of `arXiv:2506.01791v2` ($\mu_1 \ge 0$) unresolved.

In the primary source ([arXiv:2506.01791](https://arxiv.org/abs/2506.01791)), the authors state verbatim: "Three of our sublinear rates are tight for any number of DCA iterations, while for the other three regimes we conjecture exact rates, using insights from the tight analysis of gradient descent and numerical validation using the performance estimation methodology."

## Sources

- Teodor Rotaru, Panagiotis Patrinos, and François Glineur (2025), *Tight Convergence Rates in Gradient Mapping for the Difference-of-Convex Algorithm* ([arXiv:2506.01791v2](https://arxiv.org/abs/2506.01791)), Section 3.2, Conjecture 1, Equation (9).
- Teodor Rotaru, Panagiotis Patrinos, and François Glineur (2024), *Improved convergence rates for the Difference-of-Convex algorithm* ([arXiv:2403.16864v1](https://arxiv.org/abs/2403.16864)).
