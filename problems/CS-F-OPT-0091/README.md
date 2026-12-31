# Does Every Smooth Compact s-Surface Admit an S-Feasible Continuous Submodular Entropy-Like Function?

## Question

A function $f : \mathbb{R}_{\ge 0}^n \to \mathbb{R}$ is *entropy-like (EL)* (Csirmaz, Definition 1) if: (a) $f(0) = 0$; (b) $f$ is non-decreasing under the coordinatewise partial order; (c) $f$ is lattice-submodular, $f(x \wedge y) + f(x \vee y) \le f(x) + f(y)$ for all $x, y \in \mathbb{R}_{\ge 0}^n$; and (d) $f$ satisfies the diminishing-returns property along every coordinate direction $e_i$.

An *$s$-surface* (secret-sharing surface; Definition 4) is a smooth compact $(n-1)$-dimensional hypersurface $S \subset \mathbb{R}_{\ge 0}^n$ separating a downward-closed compact sublevel set (containing $0 \notin S$) from the qualified region, whose outward normal vector $\nabla S(x)$ has strictly positive coordinates at every $x \in S$. An EL function $f$ is *$S$-feasible* (Definition 5) if at every strictly positive point $x \in S$ ($x_i > 0$ for all $i$) and every coordinate $1 \le i \le n$, the left and right partial derivatives satisfy
$$f_i^-(x) - f_i^+(x) \ge 1.$$

Does every smooth compact $s$-surface $S \subset \mathbb{R}_{\ge 0}^n$ ($n \ge 2$) admit at least one $S$-feasible entropy-like function $f$?

> "The following optimization problem was considered: for a given $s$-surface $S$ find the minimal cost of an $S$-feasible EL function. The first open problem is to prove that this function set is never empty. Problem 1. Prove that for every $s$-surface $S$ there exists at least one $S$-feasible function."
> — László Csirmaz, *An optimization problem for continuous submodular functions* (`arXiv:2009.12574v2`, Section V, Problem 1; immediately followed by the finite-cost strengthening Problem 2).

The formalization in [SC1398.lean](../../Boundless/Problems/Curated/SC1398.lean) defines orthants [`NonnegOrthant`](../../Boundless/Problems/Curated/SC1398.lean#L32) and [`PosOrthant`](../../Boundless/Problems/Curated/SC1398.lean#L36), entropy-like functions [`IsELFunction`](../../Boundless/Problems/Curated/SC1398.lean#L40), one-sided partial derivatives [`HasLeftPartialDeriv`](../../Boundless/Problems/Curated/SC1398.lean#L58) and [`HasRightPartialDeriv`](../../Boundless/Problems/Curated/SC1398.lean#L66), smooth $s$-surfaces [`SSurface`](../../Boundless/Problems/Curated/SC1398.lean#L77), $S$-feasibility [`IsSFeasible`](../../Boundless/Problems/Curated/SC1398.lean#L95), Problem 1 [`ExistsSFeasibleELFunction`](../../Boundless/Problems/Curated/SC1398.lean#L103), and the sanity check [`sanity_zero_is_EL`](../../Boundless/Problems/Curated/SC1398.lean#L108).

## Known

From the source abstract (arXiv:2009.12574):

> "Real continuous submodular functions, as a generalization of the corresponding discrete notion to the continuous domain, gained considerable attention recently."


- Continuous EL functions arise as scaling limits of discrete Shannon entropy functions in multipartite secret sharing, where $\operatorname{OPT}(S) = \inf\{\max_i f_i^+(0) : f \text{ is } S\text{-feasible}\}$ yields continuous information-ratio lower bounds.
- Csirmaz (`arXiv:2009.12574v2`, Sections III–IV) proved existence and exact optimal cost $\operatorname{OPT}(S)$ when $S$ is a linear hyperplane $\sum_i c_i x_i = M$ in any dimension $n$, and when $n = 2$ and $S$ is strictly convex or strictly concave.
- Even in dimension $n = 2$ for smooth $s$-surfaces with inflection points (neither convex nor concave), as well as in dimensions $n \ge 3$ for general nonlinear $s$-surfaces, existence of an $S$-feasible EL function (Problem 1) and finite-cost feasibility (Problem 2) remain open.

## Sources

- László Csirmaz, *An optimization problem for continuous submodular functions*, `arXiv:2009.12574v2` [math.OC], Feb 2021, https://arxiv.org/abs/2009.12574.
