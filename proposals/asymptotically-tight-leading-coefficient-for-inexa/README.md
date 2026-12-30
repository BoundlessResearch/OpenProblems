# Asymptotically Tight Leading Coefficient for Inexactly Smooth Convex Minimization

## Question

Fix constants $\kappa, D > 0$ and smoothness-inexactness exponent $q \in [0, 1]$. A convex function $f : \mathbb{R}^d \to \mathbb{R}$ equipped with a subgradient oracle $g(x) \in \partial f(x)$ is *$L(\delta) = \kappa / \delta^q$-inexactly smooth* if for all $x, y \in \mathbb{R}^d$ and all $\delta > 0$,
$$
f(y) \le f(x) + \langle g(x), y - x \rangle + \frac{\kappa}{2\delta^q}\|y - x\|_2^2 + \delta.
$$
Suppose $f$ has a global minimizer $x_\star$ satisfying $\|x_0 - x_\star\|_2 \le D$, and consider any $N$-step subgradient span method starting from $x_0 \in \mathbb{R}^d$ (so $x_{k+1} \in x_0 + \mathrm{span}\{g(x_0), \dots, g(x_k)\}$ for $0 \le k < N$) in high dimension $d \ge N + 2$.

Conjecture 4.4 of Zoll and Grimmer (`arXiv:2606.01505v2`, Section 4.2):
Is the leading coefficient achieved by their Inexactly Smooth Optimized Gradient Method (`IS-OGM`) asymptotically optimal? Specifically, for every $\kappa, D > 0$, $q \in [0, 1]$, sufficiently large $N$, $d \ge N + 2$, and $x_0 \in \mathbb{R}^d$, does there exist a convex, $L(\delta) = \kappa / \delta^q$-inexactly smooth function $f : \mathbb{R}^d \to \mathbb{R}$ with $\|x_0 - x_\star\|_2 \le D$ and subgradient oracle $g$ such that every $N$-step subgradient span method satisfies
$$
f(x_N) - f(x_\star) \ge \left(\frac{(q + 1)^{\frac{q - 1}{q + 1}}}{q^{\frac{q}{q + 1}}} + o(1)\right)\frac{\kappa^{\frac{1}{q + 1}} D^{\frac{2}{q + 1}}}{(N + 1)^{\frac{2 - q}{q + 1}}}
$$
(where $0^0 = 1$ at $q = 0$, matching the limiting constant $1$)?

## Known

- **Matching upper bound (`IS-OGM`)**: In Theorem 4.3 of `arXiv:2606.01505v2`, Zoll and Grimmer analyze a tolerance-scheduled Optimized Gradient Method (`IS-OGM`) with $\delta_{n-1,n} = \left(\frac{q\kappa D^2}{(q+1)^2 (N+1)}\right)^{1/(q+1)} n^{-2/(q+1)}$ and $\delta_{\star,n} = 0$, proving the worst-case upper bound
  $$
  f(x_N) - f(x_\star) \le \left(\frac{(q + 1)^{\frac{q - 1}{q + 1}}}{q^{\frac{q}{q + 1}}} + o(1)\right)\frac{\kappa^{\frac{1}{q + 1}} D^{\frac{2}{q + 1}}}{(N + 1)^{\frac{2 - q}{q + 1}}}.
  $$
  This matches classical $\Theta\bigl(\kappa^{1/(q+1)} D^{2/(q+1)} (N+1)^{-(2-q)/(q+1)}\bigr)$ big-$O$ complexity lower bounds up to constants and improves upon Nesterov's prior universal-gradient leading constant.
- **Endpoints and Hölder smoothness**: For $(\beta, p)$-Hölder smooth convex functions, choosing suitable $\delta$ yields an `IS-OGM` upper bound with leading constant $(p + 1)^p / 2^{(p+1)/2} + o(1)$. At $q = 0$ (exact smoothness, $p = 1$, where the optimal leading constant equals $1$) and at $q = 1$ (Lipschitz nonsmooth convex minimization, $p = 0$, also yielding constant $1$ under $O(N^{-1/2})$ scaling), exact optimal subgradient methods and uniqueness questions for fixed-step smooth methods have been analyzed in follow-up work (`arXiv:2607.19240v1`, `arXiv:2609.07671v1`).
- **Status through December 2026**: Conjecture 4.4 of Zoll and Grimmer (`arXiv:2606.01505v2`, June 2026) remains open; searches across 2025–2026 first-order optimization PEP and lower-bound literature (including `arXiv:2511.10425v1`, `arXiv:2607.19240v1`, and `arXiv:2609.07671v1`) found no proof or counterexample establishing the conjectured exact leading coefficient across $q \in [0, 1]$.

In the primary source ([arXiv:2606.01505](https://arxiv.org/abs/2606.01505)), the authors state verbatim: "These enable analysis of first-order methods for any inexactly smooth convex problem class via solving convex Performance Estimation Problems (PEPs)."

## Sources

- Aaron Zoll and Benjamin Grimmer, *Inexactly Smooth Performance Estimation and New Optimized Gradient Methods*, [`arXiv:2606.01505v2`](https://arxiv.org/abs/2606.01505) (June 2026; Definition 2.1, Theorem 4.3, and Conjecture 4.4).
- Aaron Zoll and Benjamin Grimmer, *A Complete Characterization of Optimal Subgradient Methods for Lipschitz Convex Minimization*, [`arXiv:2607.19240v1`](https://arxiv.org/abs/2607.19240) (July 2026).
- Benjamin Grimmer, Sunghyeon Jo, and Chanwoo Park, *On Minimax Optimality and Uniqueness of Fixed-Step First-Order Methods for Smooth Convex Optimization*, [`arXiv:2609.07671v1`](https://arxiv.org/abs/2609.07671) (September 2026).
