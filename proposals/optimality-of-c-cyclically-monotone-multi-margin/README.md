# Optimality of c-Cyclically Monotone Multi-Marginal Transport Plans for Everywhere-Finite Costs

## Question

Do there exist Polish spaces $X_1, \dots, X_N$ ($N \ge 3$), Borel probability marginals, and an everywhere-finite cost function $c : X_1 \times \cdots \times X_N \to \mathbb{R}$ for which there exists a $c$-cyclically monotone, finite-cost transport plan $\gamma \in \mathcal{P}(X_1 \times \cdots \times X_N)$ that is not optimal?

## Known

From the source abstract (arXiv:1903.09817):

> "In the setting of optimal transport with $N\ge 2$ marginals, a necessary condition for transport plans to be optimal is that they are $c$-cyclically monotone."


- In the two-marginal setting ($N = 2$), Beiglböck, Goldstern, Maresch, and Schachermayer (2009) proved that if $c : X_1 \times X_2 \to [0, \infty)$ is real-valued and Borel measurable, then every $c$-cyclically monotone transport plan with finite total cost is optimal.
- For $N \ge 3$ marginals, Petrache (2020, `arXiv:1903.09817v1` / ESAIM: COCV 26, Article 50, Section 2.1) constructed an explicit atomic counterexample on $\mathbb{N}^N$ when the cost $c : \vec{X} \to [0, \infty]$ is allowed to take the value $+\infty$, disproving any unrestricted multi-marginal generalization of Pratelli's two-marginal atomic theorem.
- On the positive side for $N \ge 3$, Griessler (2018) proved optimality of $c$-cyclically monotone plans when $c : \vec{X} \to [0, \infty)$ is continuous and bounded above by a sum of marginal-integrable functions $\sum_{i=1}^N f_i(x_i)$, and De Pascale and Kausamo (`arXiv:2212.08375v1` / EJAM 2025) gave a variational discretization proof for continuous finite costs with compactly supported marginals.
- As recorded in De Pascale, Kausamo, and Wyczesany (`arXiv:2308.07682v2`, 2024, Section 3.1), whether $c$-cyclical monotonicity remains sufficient—or fails—for everywhere-finite real-valued costs $c : \vec{X} \to \mathbb{R}$ (for instance Borel measurable or without integrable domination) when $N \ge 3$ remains open. (The finite-valued counterexample in `arXiv:2212.08375v1` applies only to $\infty$-$c$-cyclical monotonicity for the $L^\infty$-supremum transport problem.)

## Sources

- Mircea Petrache (2020), *Cyclically monotone non-optimal $N$-marginal transport plans and Smirnov-type decompositions for $N$-flows*, ESAIM: Control, Optimisation and Calculus of Variations 26, Article 50 ([arXiv:1903.09817v1](https://arxiv.org/abs/1903.09817)), Section 2.2, Open Question 1.
- Luigi De Pascale, Anna Kausamo, and Kasia Wyczesany (2024), *60 years of cyclic monotonicity: a survey* ([arXiv:2308.07682v2](https://arxiv.org/abs/2308.07682)), Section 3.1.
- Luigi De Pascale and Anna Kausamo (2025), *Sufficiency of $c$-cyclical monotonicity in a class of multimarginal optimal transport problems*, European Journal of Applied Mathematics ([arXiv:2212.08375v1](https://arxiv.org/abs/2212.08375)).
