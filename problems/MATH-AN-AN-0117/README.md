# De Giorgi's Conjecture on Almost-Everywhere Convergence of the Fourth-Order Regularization of the 1D Perona-Malik Equation

## Question

For $\varepsilon > 0$ and initial datum $f \in C_c^\infty(\mathbb{R})$, consider the unique bounded classical global solution $u_\varepsilon : [0, +\infty) \times \mathbb{R} \to \mathbb{R}$ to the fourth-order regularized one-dimensional Perona-Malik equation
$$u_t(t, x) = -\varepsilon \, u_{xxxx}(t, x) + \left( \frac{u_x(t, x)}{1 + u_x(t, x)^2} \right)_x, \qquad u(0, x) = f(x).$$

Does the pointwise limit $\lim_{\varepsilon \to 0^+} u_\varepsilon(t, x)$ exist for Lebesgue-almost every $(t, x) \in [0, +\infty) \times \mathbb{R}$?

## Known

Originally posed by Ennio De Giorgi (1996, *Conjectures concerning some evolution problems*, Duke Math. J. 81, Conjecture 1), the Perona-Malik equation $u_t = (\phi'(u_x))_x$ with $\phi'(p) = p/(1+p^2)$ is forward-backward parabolic (changing type at $|u_x| = 1$). Its fourth-order regularization $u_t = -\varepsilon u_{xxxx} + (\phi'(u_x))_x$ is the $L^2$-gradient flow of $E_\varepsilon(u) = \int [\frac{\varepsilon}{2} u_{xx}^2 + \frac{1}{2}\log(1 + u_x^2)]\,dx$ and admits unique global smooth solutions for every $\varepsilon > 0$.

In *On De Giorgi's conjecture about the fourth order regularization of the Perona-Malik equation* (arXiv:2612.04136v1, Dec 2026), Caselli, Freguglia, and Picenni prove compactness up to a subsequence (Theorem 1.1), recover the maximum principle and total-variation monotonicity for every subsequential limit (Theorem 1.3), rule out all locally Lipschitz convex-integration weak solutions for transcritical data (Theorem 1.4), and demonstrate discontinuous dependence on initial data in $C^\infty$, concluding in Section 1.3: *"These results suggest that the fourth order regularization may single out a canonical evolution for the Perona-Malik equation, although this remains an open problem at present."*

## Lean statement

Formalized in `Statement.lean` as `AI4S.Batch207.AS1571.DeGiorgiPeronaMalikConjecture`, defining the regularized Perona-Malik PDE `IsRegPeronaMalikSolution` via smooth derivatives (`ContDiff ℝ ⊤`, `iteratedDeriv 4`, `deriv`, `peronaMalikFlux`) and Lebesgue product measure `MeasureTheory.volume.restrict`, with three proved sanity lemmas (`peronaMalikFlux_sign`, `peronaMalikFlux_abs_le_half`, `zero_isRegPeronaMalikSolution`). Compiles cleanly under Lean 4 / Mathlib `v4.36.0`.

## Sources

- [On De Giorgi's conjecture about the fourth order regularization of the Perona-Malik equation (Caselli, Freguglia, and Picenni, 2026)](https://arxiv.org/abs/2612.04136)
