# DC-Function Property of the Euclidean Distance to Graphs of General DC Functions in R^d (d >= 3)

## Question

Let $d \ge 3$ and let $g : \mathbb{R}^{d-1} \to \mathbb{R}$ be a DC function (the global difference $u - v$ of two finite convex functions $u, v : \mathbb{R}^{d-1} \to \mathbb{R}$), with graph $F = \{(y, g(y)) : y \in \mathbb{R}^{d-1}\} \subset \mathbb{R}^d$. Is the Euclidean distance function $d_F(x) := \operatorname{dist}(x, F)$ necessarily a DC function on $\mathbb{R}^d$?

## Known

From the source abstract (arXiv:1904.12223):

> "We study closed sets $F \subset {\mathbb R}^d$ whose distance function $d_F:= {\rm dist}\,(\cdot,F)$ is DC (i.e., is the difference of two convex functions on ${\mathbb R}^d$)."


- A function $f : \mathbb{R}^d \to \mathbb{R}$ is DC if $f = u - v$ for finite convex functions $u, v : \mathbb{R}^d \to \mathbb{R}$. Note that every DC function is locally Lipschitz, so the graph $F$ of a DC function $g$ is closed in $\mathbb{R}^d$.
- In *On sets in $\mathbb{R}^d$ with DC distance function* (`arXiv:1904.12223v2`, Apr/Jun 2019), Dušan Pokorný and Luděk Zajíček proved in their main theorem (Section 3) that for $d = 2$ and every DC function $g : \mathbb{R} \to \mathbb{R}$, the distance function $d_F$ to the graph $F \subset \mathbb{R}^2$ is DC on $\mathbb{R}^2$ (together with quantitative bounds on the measure second derivative of a convex control function).
- In Section 4 of `arXiv:1904.12223v2`, Pokorný and Zajíček also proved that $d_F$ is DC on $\mathbb{R}^d$ for every $d \ge 2$ whenever $g : \mathbb{R}^{d-1} \to \mathbb{R}$ is *semiconcave* (i.e., $g = \ell - v$ with $\ell$ linear and $v$ convex, or equivalently $g + c\|\cdot\|^2$ concave), via known results on graphs of convex functions (`Corollary 4` in Section 4). However, for general DC functions $g : \mathbb{R}^{d-1} \to \mathbb{R}$ in dimensions $d \ge 3$, whether $d_F$ is always DC remains open.
- In follow-up work (*A characterization of sets in $\mathbb{R}^2$ with DC distance function*, `arXiv:2006.04303v1`, June 2020), Pokorný and Zajíček completely characterized closed subsets $F \subset \mathbb{R}^2$ with DC distance function, leaving the $d \ge 3$ graph question unresolved.

## Sources

- Dušan Pokorný and Luděk Zajíček (2019), *On sets in $\mathbb{R}^d$ with DC distance function* ([arXiv:1904.12223v2](https://arxiv.org/abs/1904.12223)), Abstract and Section 1 (`Question`).
- Dušan Pokorný and Luděk Zajíček (2020), *A characterization of sets in $\mathbb{R}^2$ with DC distance function* ([arXiv:2006.04303v1](https://arxiv.org/abs/2006.04303)).
