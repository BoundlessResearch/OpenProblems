# Baldi-Kocvara Conjecture on Exact Quartic-Root SOS Degree Growth at Transversal Intersections

## Question

Let $\mathbf{g} = (g_1, g_2, \dots, g_{m+2}) \subset \mathbb{R}[x_1, \dots, x_n]$ generate an Archimedean quadratic module $\mathcal{Q}(\mathbf{g}) = \Sigma^2 + \sum_{i=1}^{m+2} \Sigma^2 g_i$, with truncated cones $\mathcal{Q}_d(\mathbf{g})$ of degree bound $d$. Suppose $g_1$ and $g_2$ intersect transversally at $z \in \mathbb{R}^n$ (i.e., $g_1(z) = g_2(z) = 0$ and $\nabla g_1(z), \nabla g_2(z)$ are linearly independent in $\mathbb{R}^n$), while $g_j(z) > 0$ for all $j > 2$.

Does the minimal SOS-representation degree $\operatorname{sosdeg}_{\mathbf{g}}(g_1 g_2 + \varepsilon)$ satisfy the exact asymptotic growth rate
$$\operatorname{sosdeg}_{\mathbf{g}}(g_1 g_2 + \varepsilon) = \Theta(\varepsilon^{-1/4}) \qquad \text{as } \varepsilon \to 0^+?$$

Equivalently, there exist constants $c, C, \varepsilon_0 > 0$ such that for all $0 < \varepsilon \le \varepsilon_0$, $g_1 g_2 + \varepsilon \in \mathcal{Q}_d(\mathbf{g})$ for some $d \le C \varepsilon^{-1/4}$ and every $d$ with $g_1 g_2 + \varepsilon \in \mathcal{Q}_d(\mathbf{g})$ satisfies $d \ge c \varepsilon^{-1/4}$.

## Known

Baldi and Kocvara (*Conjectures in Real Algebra and Polynomial Optimization through High Precision Semidefinite Programming*, arXiv:2612.07255v1, Dec 2026) investigate high-precision moment-SOS hierarchy convergence rates and state this as **Conjecture 2** in Section 2.4: *"Then $\operatorname{sosdeg}_{\mathbf{g}}(g_1 g_2 + \varepsilon) = \Theta(\varepsilon^{-1/4})$ as $\varepsilon \to 0$."*

Since $g_1 g_2 \ge 0$ on the semialgebraic set $\mathcal{S}(\mathbf{g})$ with $g_1(z) g_2(z) = 0$ and indefinite Hessian at $z$, $g_1 g_2 \notin \mathcal{Q}(\mathbf{g})$, while Putinar's Positivstellensatz ensures $g_1 g_2 + \varepsilon \in \mathcal{Q}(\mathbf{g})$ for every $\varepsilon > 0$. An $O(\varepsilon^{-1/4})$ upper bound is noted in arXiv:2612.07255v1 and in Blomenhofer et al. (arXiv:2610.24638, Remark 2.13), which explicitly highlights the general transversal lower bound as open.

## mathematical formulation

Formalized in the mathematical statement as `AS1568.BaldiKocvaraConjecture2`, defining `IsSOS`, `InTruncatedQuadMod`, `InQuadMod`, `IsArchimedeanQuadMod`, and `IntersectTransversally` via multivariate polynomial partial derivatives (`MvPolynomial.pderiv`) and linear independence of gradients, together with three proved sanity lemmas (`isSOS_zero`, `isSOS_eval_nonneg`, `inTruncatedQuadMod_mono`). Compiles cleanly under Lean 4 / Mathlib `v4.36.0`.

## Sources

- [Conjectures in Real Algebra and Polynomial Optimization through High Precision Semidefinite Programming (Baldi and Kocvara, 2026)](https://arxiv.org/abs/2612.07255)
