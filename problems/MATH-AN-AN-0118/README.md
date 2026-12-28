# Kolmogorov's 1-Lipschitz Polygon Mapping Problem for Compact Planar Sets

## Question

Let $K \subseteq \mathbb{R}^2$ be a compact set, and denote by $\lambda$ two-dimensional Lebesgue measure. For every $\varepsilon > 0$, does there exist a $1$-Lipschitz map $f : K \to \mathbb{R}^2$ such that $f(K)$ is a polygon (a bounded set in $\mathbb{R}^2$ whose topological boundary $\partial f(K)$ can be covered by finitely many lines) and
$$\lambda(f(K)) \ge \lambda(K) - \varepsilon?$$

## Known

- Kolmogorov proposed this problem in 1932 for general finite-measure bounded measurable sets $A \subseteq \mathbb{R}^2$. Balka, Elekes, and Máthé (`arXiv:1210.5758v2`) showed that the answer is negative in general, constructing a bounded open simply connected counterexample $A$ satisfying $\lambda(\overline{A}) > \lambda(A)$ for which no $1$-Lipschitz image can even be Jordan measurable for sufficiently small $\varepsilon > 0$.
- Their obstruction relies on $\lambda(\overline{A}) > \lambda(A)$ and fails for compact sets. As Gáspár writes (`arXiv:2501.00415v2`, Abstract and Section 1): *"The answer is negative in general, however, the case of compact sets is still open."*
- By Balka–Elekes–Máthé (`arXiv:1210.5758v2`) and Gáspár (`arXiv:2501.00415v2`, Corollary 1.8), for every dimension $d \ge 2$, every compact set $K \subseteq \mathbb{R}^d$ being *measure Kolmogorov* is equivalent to every compact set $K \subseteq \mathbb{R}^d$ being *distance Kolmogorov* (approximable by a $1$-Lipschitz map $f$ onto a polyhedron with $|f(x) - x| \le \varepsilon$ on $K$), though the implication for an individual compact set (including compact Lebesgue null sets) remains open.
- Gáspár (`arXiv:2501.00415v2`, Theorem 1.9) proved that every bounded set $A \subseteq \mathbb{R}^d$ whose boundary has generalized-strip outer measure $\gamma(\partial A) = 0$ (including planar tube-null boundaries such as the Sierpiński carpet) is both distance and measure Kolmogorov.
- In November 2026, Gáspár (`arXiv:2610.38834v2`, Section 1 and Corollaries) resolved Laczkovich's Lipschitz mapping problem, proved that Jordan measurable sets are measure Kolmogorov and compact Lebesgue null sets are distance Kolmogorov, and resolved the $\gamma$-strip questions from `arXiv:2501.00415v2`, while explicitly reconfirming that *"for compact $A$, the question is open."*

## Sources

- Attila Gáspár (2025), *On a question of Kolmogorov* ([arXiv:2501.00415v2](https://arxiv.org/abs/2501.00415)), Abstract and Section 1 (Question 1.1, Definition 1.2, Definition 1.3, Corollary 1.8).
- Attila Gáspár (2026), *Solution of Laczkovich's Lipschitz mapping problem* ([arXiv:2610.38834v2](https://arxiv.org/abs/2610.38834)), Section 1.
- Richárd Balka, Márton Elekes, and András Máthé (2013), *Answer to a question of Kolmogorov* ([arXiv:1210.5758v2](https://arxiv.org/abs/1210.5758)).
