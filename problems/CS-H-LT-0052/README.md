# Linear-Memory Sufficiency for Clean Parity Learning Near the Exponential Sample Endpoint

## Question

For clean parity learning over $\mathbb{F}_{2}^{d}$ in the one-pass layered branching-program model at sample count $\log_{2} m = d - d^{3/5} + O(1)$ (and more generally throughout the sub-quadratic shortfall regime $d^{1/2} \ll \Delta \ll d^{2/3}$ where $\Delta^{3}/d \ll d \ll \Delta^{2}$), determine whether $b^{*}(d, m) = O(d)$ saved bits suffice for exact recovery with probability at least $2/3$, or whether $b^{*}(d, m) = \omega(d)$ (for instance $\Theta(\Delta^{2})$) is required; determine the tight asymptotic growth order of $b^{*}(d, m)$ as a function of $(d, \Delta)$ across the entire range $12d \le m \le 2^{d}$.

## Known

Let $X \in \mathbb{F}_{2}^{d}$ be a uniformly random hidden parity vector, and let a one-pass learner observe $m$ clean independent examples $(a_{1}, a_{1} \cdot X), \dots, (a_{m}, a_{m} \cdot X)$ where each $a_{i} \in \mathbb{F}_{2}^{d}$ is independent and uniform and $a_{i} \cdot X = \sum_{j=1}^{d} a_{i, j} X_{j} \pmod{2}$. The learner is modeled as a layered branching program of length $m$ and width at most $2^{b}$ (retaining at most $b$ saved bits between updates), with a public sample index, an independent random tape, and unrestricted computation within each single-example update (**Definitions 2.1-2.3**). Let $b^{*}(d, m)$ denote the minimum number of saved bits $b$ for which there exists a learner recovering $X$ exactly with probability at least $2/3$, and write $\Delta = d - \log_{2} m$ for the sample-exponent shortfall when $12d \le m \le 2^{d}$.

In `arXiv:2612.42478v1`, Farhat and Didehvar establish global memory-sample bounds across every scale (**Section 8.2**, combining **Theorem 1**, **Proposition 13**, and **Corollary 21**): there exist absolute constants $c_{1}, c_{2} > 0$ such that for all sufficiently large $d$ and $12d \le m \le 2^{d}$,
$$c_{1}\left(d + \frac{\Delta^{3}}{d}\right) \le b^{*}(d, m) \le c_{2}\left(d + \Delta^{2}\right).$$
More sharply, **Corollary 21** gives $b \ge (1/27 - o(1))\Delta^{3}/d$ whenever $d \le b = o(d^{2})$, while **Proposition 13** achieves exact recovery with probability at least $2/3$ using $O(b^{1/4} 2^{d - 2\sqrt{b}})$ clean examples, yielding $b^{*}(d, m) \le \Delta^{2}/4 + (\Delta/4)\log_{2}\Delta + O(\Delta)$.

This leaves a polynomial-exponent gap near the endpoint $\log_{2} m = d - d^{3/5} + O(1)$ (where $\Delta = \Theta(d^{3/5})$): here the lower bound $\Delta^{3}/d = \Theta(d^{4/5})$ falls below the trivial readout floor $b \ge d$, whereas the best upper bound requires $b = \Theta(\Delta^{2}) = \Theta(d^{6/5})$ saved bits. **Proposition 22** (Appendix E) proves that optimizing checkpoint placements in the paper's two checkpoint-moment estimates cannot narrow this gap below $\Delta^{3}/d$.

Primary source open-problem quote: > "Whether $O(d)$ saved bits suffice at this sample count remains open."

## Sources

- [Memory and Sample Complexity of Learning Parities and Boolean Polynomials (arXiv:2612.42478)](https://arxiv.org/abs/2612.42478)
