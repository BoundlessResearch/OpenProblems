# Lezanski-Polyak-Lojasiewicz Exponent Dichotomy on Quadric Surfaces

## Question

For a smooth manifold $Q \subset \mathbb{R}^n$ and differentiable objective $f : \mathbb{R}^n \to \mathbb{R}$ attaining $f_0 = \min_{x \in Q} f(x)$ at $x^*$, let $P_{T_x}$ denote orthogonal projection onto the tangent subspace $T_x Q$. The **Leżański–Polyak–Łojasiewicz (LPL) condition** with exponent $\alpha \ge 1$ holds near $x^*$ if there exists $\mu > 0$ such that $\|P_{T_x} f'(x)\|^\alpha \ge \mu (f(x) - f_0)$ for all $x \in Q$ sufficiently close to $x^*$.

Conjecture 1 of Balashov, Polyak, and Tremba (`arXiv:1906.11580v1`, Section 2.1):

> **Let $A_i \in \mathbb{R}^{n \times n}$ be a symmetric matrix, $b_i \in \mathbb{R}^n$, $i = 1, 2$ and $c \in \mathbb{R}$. Suppose that the set $Q$ is a quadric nonempty surface, i.e. $Q = \{x \in \mathbb{R}^n \mid (x, A_1 x) + (b_1, x) + c = 0\}$, $f(x) = (x, A_2 x) + (b_2, x)$ and there exists a unique point of the global minimum for the problem $\min_Q f$. Then the exponent $\alpha$ in the LPL condition near the global minimum equals $2$ or $\frac{4}{3}$.**

## Known

- **2D circular model (Example 2 of `arXiv:1906.11580v1`)**: Minimizing $f(x, y) = y - p x^2$ on the circle $x^2 + (y - \frac{1}{2})^2 = \frac{1}{4}$ around the unique global minimum $(0, 0)$ yields sharp LPL exponent $\alpha = 2$ for every $p \in (0, 1)$, and degenerates to $\alpha = \frac{4}{3}$ at the osculating critical parameter $p = 1$.
- **Subsequent partial results**: Balashov and Tremba (`arXiv:1912.04660v1`, December 2019) analyzed LPL and error-bound conditions on smooth and proximally smooth manifolds; Balashov (2021; *Izv. Saratov Univ.* 2023) established the dichotomy and gradient-projection convergence rates in special 2D cases such as quadratic minimization on ellipses.
- **Status through December 2026**: Open in general dimension $n$ for arbitrary smooth quadric surfaces $Q \subset \mathbb{R}^n$.

In the primary source ([arXiv:1906.11580](https://arxiv.org/abs/1906.11580)), the authors state verbatim: "Minimization of a smooth function on a sphere or, more generally, on a smooth manifold, is the simplest non-convex optimization problem."

## Sources

- M. V. Balashov, B. T. Polyak, and A. A. Tremba, *Gradient projection and conditional gradient methods for constrained nonconvex minimization*, Numerical Functional Analysis and Optimization **41**(11):1344–1369 (2020) / [`arXiv:1906.11580v1`](https://arxiv.org/abs/1906.11580) (June 2019; Section 2.1, Definition 1 and Conjecture 1).
- M. V. Balashov and A. A. Tremba, *Error bound conditions and convergence of optimization methods on smooth and proximally smooth manifolds*, [`arXiv:1912.04660v1`](https://arxiv.org/abs/1912.04660) (December 2019).
- M. V. Balashov, *Gradient projection method on an ellipse in a problem of quadratic minimization*, Izvestiya of Saratov University. Mathematics. Mechanics. Informatics **23**(1):4–10 (2023), [`doi:10.18500/1816-9791-2023-23-1-4-10`](https://doi.org/10.18500/1816-9791-2023-23-1-4-10).
