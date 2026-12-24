# Is hole detection in superlevel sets of a polynomial density in the existential theory of the reals ($\exists\mathbb R$)?

## Question

The Hole Detection problem takes an integer-coefficient polynomial $P:\mathbb R^d\to\mathbb R$ and a rational threshold $\tau$, and asks whether the superlevel set $S=\{z\in\mathbb R^d:P(z)\ge\tau\}$ contains a topological hole, i.e. a closed loop in $S$ that is not contractible within $S$. Majumdar proves Hole Detection is $\exists\mathbb R$-hard. Is Hole Detection also a MEMBER of $\exists\mathbb R$ — equivalently, is there a polynomial-time many-one reduction from Hole Detection to the feasibility problem $\mathrm{FEAS}_{\mathbb R}$ of the existential theory of the reals?

## Known

Majumdar ("How Hard Is Continuous Clustering? Lower Bounds from the Existential Theory of the Reals", arXiv:2604.26972, 24 Apr 2026) shows that, for clustering defined via a continuous polynomial density, detecting separated high-density points and valley detection are $\exists\mathbb R$-complete, while "counting connected pieces and detecting holes are at least as hard as the existential theory of the reals, but their exact complexity remains open." He notes that "placing them inside that class would need a major advance in real algebraic geometry", so only $\exists\mathbb R$-hardness (a lower bound) is established and $\exists\mathbb R$-membership is open. Here $\exists\mathbb R$ is the closure of $\mathrm{FEAS}_{\mathbb R}$ under polynomial-time many-one reductions. arXiv searches (including a title query) and a web search in December 2026 found no membership result or other resolution.

## Sources

- [How Hard Is Continuous Clustering? Lower Bounds from the Existential Theory of the Reals](https://arxiv.org/abs/2604.26972)
