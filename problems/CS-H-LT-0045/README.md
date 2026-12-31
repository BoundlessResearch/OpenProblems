# Fine-grained nearest-neighbor adaptive query lower bounds for compact Euclidean domains and $\ell_p$-norms

## Question

Consider the problem of exactly reconstructing a hidden finite set $H \subset K$ of $n$ points via adaptive nearest-neighbor oracle queries $q \in K \mapsto \arg\min_{h \in H} \|q - h\|$, where $K \subset \mathbb{R}^d$ is a compact domain. Can the $\exp(\Omega(d))$ query lower bound for the $\ell_2$-ball (even at $n=2$) and the $n \exp(\Omega(d))$ query lower bound for the $\ell_2$-cone be extended to all compact domains $K \subset \mathbb{R}^d$ with non-empty interior, and generalized from Euclidean $\ell_2$ to general $\ell_p$-norms?

## Known

From the source abstract (arXiv:2608.07352):

> "We study the problem of learning nearest-neighbor maps from adaptive queries, which is equivalent to the following problem of reconstructing a hidden set $H$ via a nearest-neighbor query oracle."


- Black and So (2026) established a tight worst-case query complexity characterization $\Theta(n \kappa)$ across arbitrary compact subsets $K \subset \mathbb{R}^d$ of finite-dimensional normed spaces, where $\kappa$ is the kissing number of the norm.
- For $\ell_2$, they proved $\exp(\Omega(d))$ lower bounds on the unit ball (even for $n = 2$) and $n \exp(\Omega(d))$ lower bounds on a cone, contrasting with a randomized $O(\min(n, d))$ query algorithm on the $\ell_2$ unit sphere (which has empty interior).
- Whether every compact domain with non-empty interior incurs exponential-in-$d$ lower bounds, and how these fine-grained lower bounds behave under $\ell_p$-norms, remain open.

## Sources

- Hadley Black and Geelon So, "Learning Nearest-Neighbor Maps from Adaptive Queries", [arXiv:2608.07352](https://arxiv.org/abs/2608.07352), Aug 2026, Section 1.2.
