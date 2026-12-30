# Non-Convex Fixed-Area and Fixed-Perimeter Second Robin Eigenvalue Optimization on Exterior Planar Domains

## Question

Let $\Omega \subset \mathbb{R}^2$ be a bounded simply connected smooth domain with exterior domain $\Omega^{\mathrm{ext}} := \mathbb{R}^2 \setminus \overline{\Omega}$, and let $\lambda_2^\alpha(\Omega^{\mathrm{ext}}) \le 0$ denote the second min-max level (second discrete eigenvalue below the essential spectrum $[0, \infty)$ when strictly negative) of the exterior Robin Laplacian $-\Delta_\alpha^{\Omega^{\mathrm{ext}}}$ with negative boundary parameter $\alpha < 0$, defined via the quadratic form
$$\mathfrak{q}_\alpha^{\Omega^{\mathrm{ext}}}[u] = \int_{\Omega^{\mathrm{ext}}} |\nabla u|^2 \, \mathrm{d}x + \alpha \int_{\partial \Omega} |u|^2 \, \mathrm{d}\sigma, \qquad u \in H^1(\Omega^{\mathrm{ext}}).$$
For $\mathcal{B}_R \subset \mathbb{R}^2$ denoting the disk of radius $R > 0$:

1. Does the fixed-area maximizer inequality $\lambda_2^\alpha(\Omega^{\mathrm{ext}}) \le \lambda_2^\alpha(\mathcal{B}_R^{\mathrm{ext}})$ (with $|\Omega| = |\mathcal{B}_R|$) hold for all bounded simply connected smooth planar domains $\Omega$ without requiring $\Omega$ to be convex?
2. Does the stronger fixed-perimeter inequality $\lambda_2^\alpha(\Omega^{\mathrm{ext}}) \le \lambda_2^\alpha(\mathcal{B}_R^{\mathrm{ext}})$ (with $|\partial\Omega| = |\partial\mathcal{B}_R|$) hold for convex or general simply connected planar domains?

## Known

- Krejčiřík and Lotoreichik (2023/2024, [KL24, Conjecture 1.2]) conjectured that $\mathcal{B}_R^{\mathrm{ext}}$ maximizes $\lambda_2^\alpha(\Omega^{\mathrm{ext}})$ under both fixed-area and fixed-perimeter constraints for bounded simply connected planar domains (having earlier established both inequalities for the first eigenvalue $\lambda_1^\alpha(\Omega^{\mathrm{ext}})$ without convexity).
- In `arXiv:2610.34320v1` (October 2026), Krejčiřík and Lotoreichik proved the fixed-area inequality $\lambda_2^\alpha(\Omega^{\mathrm{ext}}) \le \lambda_2^\alpha(\mathcal{B}_R^{\mathrm{ext}})$ under the additional assumption that $\Omega$ is a convex $C^\infty$-smooth domain (with strict inequality for non-circular convex domains whenever $\alpha < -1/R$), using parallel coordinates with a distance-dependent angular phase.
- As the authors state in the Abstract and Remark 2 of `arXiv:2610.34320v1`, relaxing the convexity assumption in the fixed-area problem and establishing the stronger fixed-perimeter comparison (which does not follow by scaling) both remain open.

In the primary source ([arXiv:2610.34320](https://arxiv.org/abs/2610.34320)), the authors state verbatim: "Relaxing the convexity and the perimeter constraint remain open problems."

## Sources

- David Krejčiřík and Vladimir Lotoreichik (2026), *Optimization of the second Robin eigenvalue on a planar exterior domain under fixed area constraint* ([arXiv:2610.34320v1](https://arxiv.org/abs/2610.34320)), Abstract and Section 2, Remark 2.
- David Krejčiřík and Vladimir Lotoreichik (2023), *Optimisation and monotonicity of the second Robin eigenvalue on a planar exterior domain* ([arXiv:2307.14286v1](https://arxiv.org/abs/2307.14286)), Conjecture 1.2.
