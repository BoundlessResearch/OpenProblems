# PSPACE-Hardness of Distinguishing Causal Distance Zero from Constant Gap for Logarithmic-Depth Balanced Decision Trees

## Question

Given two Boolean programs $F, G : \{0, 1\}^N \to \{0, 1\}$, their causal (adapted transport) distance is defined by
$$d(F, G) := \min_{e} \Pr_{X \sim \mathrm{Unif}(\{0,1\}^N)}\!\left[ F(X) \neq G(e(X)) \right],$$
where the minimum is taken over all causal couplings $e$ that flip each coin $X_i$ as a function of only the prefix $X_0, \dots, X_{i-1}$ observed so far.

Is distinguishing $d(F, G) = 0$ from $d(F, G) \ge \gamma$ $\mathsf{PSPACE}$-hard for balanced Boolean decision trees ($\Pr[F(X) = 1] = \Pr[G(X) = 1] = 1/2$) of logarithmic depth $O(\log N)$ and some fixed constant $\gamma > 0$?

## Known

- In Ben Daniel (`arXiv:2612.12703v1` and companion paper `arXiv:2612.12708v1`, December 2026), exact causal distance on explicit lookup tables or time-ordered programs is computable in polynomial time by dynamic programming, whereas succinct programs make causal-distance estimation $\mathsf{PSPACE}$-complete.
- For balanced Boolean programs represented as sparse $\mathbb{F}_2$-polynomials of degree $O(\log^* N)$, distinguishing $d = 0$ from $d \ge \gamma$ is proved $\mathsf{PSPACE}$-complete for every fixed $\gamma < 1/2$.
- For explicit balanced decision trees of logarithmic depth $O(\log N)$, distinguishing $d = 0$ from $d \ge 1/N$ is proved $\mathsf{PSPACE}$-complete, and distinguishing an interior gap ($d \le d_0$ vs. $d \ge d_0 + \gamma$) around $1/4$ is $\mathsf{PSPACE}$-complete via stochastic 3-SAT.
- As discussed after Problem 4 of `arXiv:2612.12703v1` (and Open Problem 1 of `arXiv:2612.12708v1`), querying a single random entry of a transcript only forces inverse-length disagreement $1/N$, so achieving a constant gap $\gamma > 0$ at $d = 0$ with $O(\log N)$-depth decision trees remains open.

In the primary source ([arXiv:2612.12703](https://arxiv.org/abs/2612.12703)), the authors state verbatim: "Before each fair input bit arrives, let a matching of the two runs choose, from the two pasts only, whether the second tape copies that bit or flips it."

## Sources

- Sebastian Ben Daniel (2026), *Causal distance: comparing randomized computations that must be matched in time* ([arXiv:2612.12703v1](https://arxiv.org/abs/2612.12703)), Section 7, Problem 4 (`pr:dt`).
- Sebastian Ben Daniel (2026), *The complexity of causal distance between randomized computations* ([arXiv:2612.12708v1](https://arxiv.org/abs/2612.12708)), Section 8, Open Problems.
