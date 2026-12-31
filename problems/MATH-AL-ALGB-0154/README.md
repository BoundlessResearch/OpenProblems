# Algebraic Hyperbolicity of the Adjoint Linear System |K_X + (3n+1)L|

## Question

Let $X$ be a smooth projective complex variety of dimension $n \ge 2$ with canonical divisor $K_X$, and let $L$ be an ample Cartier divisor on $X$. Recall that a projective variety $D$ is *(Demailly) algebraically hyperbolic* if there exist a constant $\varepsilon > 0$ and an ample divisor $A$ on $D$ such that every nonconstant morphism $f : C \to D$ from a smooth projective curve $C$ of geometric genus $g(C)$ satisfies
$$2g(C) - 2 \ge \varepsilon \deg(f^* A).$$
A linear system $|E|$ on $X$ is *hyperbolic* if a very general element $D_E \in |E|$ is algebraically hyperbolic.

Does **Conjecture 1.1** of Joaquín Moraga and Wern Yeong (`arXiv:2412.01811v2`, Section 1) hold: for every smooth projective variety $X$ over $\mathbb{C}$ of dimension $n \ge 2$ and every ample Cartier divisor $L$ on $X$, is the adjoint linear system $|K_X + (3n+1)L|$ hyperbolic (i.e., is a very general member of $|K_X + (3n+1)L|$ algebraically hyperbolic)?

## Known

From the source abstract (arXiv:2412.01811):

> "Let $X$ be a $n$-dimensional smooth projective variety and $L$ be an ample Cartier divisor on $X$."


- Moraga and Yeong (`arXiv:2412.01811v2`, Conjecture 1.1, Abstract & Section 1) pose this Fujita-inspired hyperbolicity conjecture for adjoint bundles, noting that the coefficient $3n+1$ is sharp (attained by curves in $\mathbb{P}^2$) and observing that it is known for surfaces ($n=2$), $\mathbb{P}^n$, products of projective spaces, Grassmannians $G(k,n)$, and products of Grassmannians, while pseudo-hyperbolicity holds for abelian varieties.
- **Toric varieties (`arXiv:2412.01811v2`):** Moraga and Yeong prove **Theorem 1.2** showing that if $X$ is a smooth projective toric variety of dimension $n$, then $|K_X + (3n+1)L|$ is hyperbolic (and pseudo-hyperbolic when $X$ is Gorenstein toric). For Gorenstein toric threefolds $X$, **Theorem 1.3** shows $|K_X + 9L|$ is hyperbolic.
- **Recent progress (2025–2026):**
  - Kwon and Seo (`arXiv:2508.09414v2`, updated April 2026) prove Conjecture 1.1 for spherical varieties with smooth orbit closures (and in particular horospherical varieties).
  - Ito, Moraga, Raychaudhury, and Yeong (`arXiv:2511.20827v2`, December 2025) establish hyperbolicity and pseudo-hyperbolicity of $|K_X + mL|$ for $m \ge 3n+1$ on smooth projective varieties ($n \ge 3$) whose tangent bundle $T_X$ satisfies positivity conditions.
- **Why prose-only:** Mathlib v4.36.0 currently lacks formal infrastructure for smooth projective varieties over $\mathbb{C}$, Cartier divisors, canonical bundles $K_X$, ample line bundles, linear systems $|E|$ and "very general" elements (countable intersections of Zariski opens), curve geometric genus, and Demailly algebraic hyperbolicity, so the conjecture is staged without a mathematical formulation (note that the submitted batch `Mod05` stub also erroneously stated `1 <= n` instead of `2 <= n`).

## Sources

- Joaquín Moraga and Wern Yeong, *A hyperbolicity conjecture for adjoint bundles*, [arXiv:2412.01811](https://arxiv.org/abs/2412.01811) (v2, May 2025, Conjecture 1.1).
- Minseong Kwon and Haesong Seo, *Algebraic hyperbolicity of adjoint linear systems on spherical varieties*, [arXiv:2508.09414](https://arxiv.org/abs/2508.09414) (v2, April 2026).
- Atsushi Ito, Joaquín Moraga, Debaditya Raychaudhury, and Wern Yeong, *Hyperbolicity of adjoint linear series on varieties with positive tangent bundle*, [arXiv:2511.20827](https://arxiv.org/abs/2511.20827) (v2, December 2025).
