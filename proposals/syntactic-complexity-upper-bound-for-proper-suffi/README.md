# Syntactic Complexity Upper Bound for Proper Suffix-Convex Regular Languages

## Question

For every integer $n \ge 3$, is the syntactic complexity (the size of the syntactic semigroup $\Sigma^+ / {\approx_L}$, equivalently the size of the transition semigroup of a minimal DFA) of every *proper suffix-convex* regular language of state complexity at most $n$ bounded above by
$$n(n - 1)^{n-2} + (n - 1)^2?$$

A regular language $L \subseteq \Sigma^*$ is *suffix-convex* if whenever $u v w \in L$ and $w \in L$ we also have $v w \in L$; it is *proper suffix-convex* if it is suffix-convex and neither a left ideal ($\Sigma^* L \subseteq L$), nor suffix-closed, nor suffix-free.

## Known

- Sinnamon (2018) introduces suffix-convex triple systems to characterize suffix-convex DFAs and establishes matching upper and lower bounds for general suffix-convex languages versus restricted subclasses.
- For general suffix-convex languages, the conjectured bound does not hold because a left-ideal language stream achieves syntactic complexity $n^{n-1} + n - 1$ (Brzozowski and Ye, 2011; this witness is also maximal among suffix-closed languages).
- Computational experiments and structural analysis via triple systems support Conjecture 1 for proper suffix-convex languages, though a proof for all $n \ge 3$ remains open.

In the primary source ([arXiv:1805.03375](https://arxiv.org/abs/1805.03375)), the authors state verbatim: "We find tight upper bounds for reversal, star, product, and boolean operations of proper suffix-convex languages, and we conjecture on the size of the largest syntactic semigroup."

## Sources

- Corwin Sinnamon (2018), *Complexity of Proper Suffix-Convex Regular Languages* ([arXiv:1805.03375v2](https://arxiv.org/abs/1805.03375)), Section 6, Conjecture 1.
