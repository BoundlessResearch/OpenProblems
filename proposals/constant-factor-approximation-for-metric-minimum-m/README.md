# Constant-Factor Approximation for Metric Minimum Multistage Perfect Matching for T > 3

## Question

In the **Metric Minimum Multistage Perfect Matching** problem ($\mathrm{Metric\text{-}Min\text{-}MPM}$), we are given a sequence of $T$ complete undirected graphs on the same even-cardinality vertex set $V$ ($|V| = n = 2k$), stage-dependent edge cost functions $c_t : E \to \mathbb{R}_{\ge 0}$ ($t \in \{1, \dots, T\}$) obeying the triangle inequality $c_t(u, v) + c_t(v, w) \ge c_t(u, w)$ at every time step $t$, and a transition cost factor $M \ge 0$. A feasible solution is a sequence $S = (M_1, \dots, M_T)$ of perfect matchings, one for each stage, and the objective is to minimize the sum of stage matching costs plus transition costs:
$$\mathrm{cost}(S) = \sum_{t=1}^{T} c_t(M_t) + M \sum_{t=1}^{T-1} |M_{t+1} \setminus M_t|.$$

Bampis, Escoffier, Lampis, and Paschos (`LIPIcs.SWAT.2018.7`, Section 3) proved that $\mathrm{Metric\text{-}Min\text{-}MPM}$ is $\mathrm{APX}$-hard already for $T = 2$, and devised polynomial-time $3$-approximation algorithms for $T = 2$ and $T = 3$ stages. However, their structural guessing/matching completion argument does not extend beyond $3$ stages.

**Open Problem (`LIPIcs.SWAT.2018.7`, Section 5):** Does there exist a polynomial-time constant-factor approximation algorithm for $\mathrm{Metric\text{-}Min\text{-}MPM}$ when the number of time steps satisfies $T > 3$?

## Known

From the source abstract (arXiv:2002.06887):

> "In multistage perfect matching problems we are given a sequence of graphs on the same vertex set and asked to find a sequence of perfect matchings, corresponding to the sequence of graphs, such that consecutive matchings are as similar as possible."


- Without the triangle inequality, Gupta et al. (2014) showed $\mathrm{Min\text{-}MPM}$ is inapproximable within $n^{1-\varepsilon}$ for $T = 8$, and Bampis, Escoffier, Lampis, and Paschos (`LIPIcs.SWAT.2018.7`, Theorem 2) proved $n^{1-\varepsilon}$-inapproximability already on bipartite graphs for $T = 2$ with $\{0, \infty\}$ weights and $M = 1$ unless $\mathrm{P} = \mathrm{NP}$.
- For $\mathrm{Metric\text{-}Min\text{-}MPM}$, Bampis et al. (`LIPIcs.SWAT.2018.7`, Section 3) established $\mathrm{APX}$-hardness for $T = 2$ and $3$-approximation algorithms for $T = 2$ and $T = 3$.
- Chimani, Troost, and Wiedera (`arXiv:2002.06887v3`, MFCS 2020 / *Algorithmica* 2022) confirmed that no non-trivial (constant-factor) approximation algorithm is known for $\mathrm{Metric\text{-}Min\text{-}MPM}$ on more than three stages, while studying unweighted union/intersection multistage matching ($\mathrm{MIM}$/$\mathrm{MUM}$) whose $O(\sqrt{\mu})$/$O(\tau)$-style bounds do not yield constant-factor approximations for $\mathrm{Metric\text{-}Min\text{-}MPM}$ with $T > 3$.

## Sources

- Evripidis Bampis, Bruno Escoffier, Michael Lampis, and Vangelis Th. Paschos, "Multistage Matchings", *SWAT 2018*, [LIPIcs.SWAT.2018.7](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.SWAT.2018.7), Sections 1, 3, and 5.
- Markus Chimani, Niklas Troost, and Tilo Wiedera, "Approximating Multistage Matching Problems", MFCS 2020 / *Algorithmica* (2022), [arXiv:2002.06887](https://arxiv.org/abs/2002.06887), Section 1.
