# Constant-Factor Approximation Independent of gamma and epsilon for Dynamic Ordered k-Median

## Question

In **Dynamic Ordered $k$-Median**, a finite metric space evolves over $T$ discrete time steps with dynamic client sets $C_t$, facility sets $F_t$, non-increasing ordered weight vectors $w^{(t)}$ bounded below by $\epsilon > 0$, and a movement-cost coefficient $\gamma > 0$ penalizing changes in the $k$ open facilities between consecutive steps. The objective is to minimize the sum over all time steps of the ordered $k$-median service cost plus $\gamma$ times the facility movement cost.

Does Dynamic Ordered $k$-Median admit a polynomial-time constant-factor approximation algorithm whose approximation ratio is independent of both $\gamma$ and $\epsilon$, or is a dependence on $\gamma$ or $\epsilon$ unavoidable?

## Known

- Deng, Li, and Rabani (ESA 2020, Theorem 10; full version in JCSS 2022) gave an approximation algorithm for Dynamic Ordered $k$-Median whose approximation factor depends on both the movement-cost coefficient $\gamma$ and the weight lower bound $\epsilon$.
- In Section 4 (p. 37:13), they write: *"It would be very interesting to remove the dependency of $\gamma$ (the coefficient of movement cost) and $\epsilon$ (the lower bound of the weight) from the approximation factor for Dynamic Ordered $k$-Median in Theorem 10, or show such dependency is inevitable. We leave it as an important open problem. We note that a constant approximation factor for Dynamic Ordered $k$-Median without depending on $\gamma$ would imply a constant approximation for stochastic $k$-server, for which only a logarithmic-factor approximation algorithm is known [10]."*
- Removing the dependence on $\gamma$ alone would therefore yield a major breakthrough on the stochastic $k$-server problem.

## Sources

- Shichuan Deng, Jian Li, and Yuval Rabani, *Approximation Algorithms for Clustering with Dynamic Points*, ESA 2020, LIPIcs Vol. 173, Article 37, pp. 37:1–37:15 ([PDF](https://drops.dagstuhl.de/storage/00lipics/lipics-vol173-esa2020/LIPIcs.ESA.2020.37/LIPIcs.ESA.2020.37.pdf)).
