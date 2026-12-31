# Polynomial-Time Complexity of Every Fixed Causal-Distance Gap for Quartics over F_2

## Question

For pairs $(P, Q)$ of degree-$4$ (quartic) polynomials over $\mathbb{F}_2$ on $N$ ordered random bits $X = (X_1, \dots, X_N) \in \{0,1\}^N$ given explicitly in Algebraic Normal Form, is every fixed constant gap problem for the causal (bicausal) distance $d(P, Q) = \min_e \Pr[P(X) \neq Q(Y)]$—distinguishing $d(P, Q) = 0$ from $d(P, Q) \ge \varepsilon$ for any fixed constant $\varepsilon \in (0, 1]$—decidable in polynomial time ($\mathsf{P}$)?

## Known

From the source abstract (arXiv:2612.12703):

> "Two randomized programs can produce identically distributed outputs while committing to them at different moments: one reads its answer off the first coin, the other off the last."


- For degree-$2$ (quadratic) $\mathbb{F}_2$ polynomials, $d = 0$ is decidable exactly in polynomial time via causal normal forms, and $d(P, Q)$ admits a deterministic FPTAS (`arXiv:2612.12703v1`, Section 6.4).
- For degree-$3$ (cubic) polynomials, exact zero testing ($d = 0$) and the vanishing-gap promise problem $d = 0$ vs $d \ge c \cdot 2^{-\log^*(N+2)}$ are $\mathsf{PSPACE}$-complete, whereas a causal junta theorem implies that for every fixed $\varepsilon > 0$, $d(P, Q)$ can be approximated within additive error $\varepsilon$ in deterministic polynomial time (Section 6.4), placing every fixed gap in $\mathsf{P}$.
- For degree-$4$ (quartic) polynomials, multiplying a degree-$3$ accumulator once more tightens the $\mathsf{PSPACE}$-completeness hardness gap to $d = 0$ vs $d \ge c_4 (3/8)^{T(N)}$ where $T$ counts iterations of $\log^*$, while the fixed-gap regime remains open (`arXiv:2612.12703v1`, Section 6.4 and Section 7, Problem 5).
- As noted by Ben Daniel (`arXiv:2612.12703v1`, `L647-649`), the structure theorem of Haramaty and Shpilka covers biased quartics, so the missing ingredient for extending the cubic algorithm is the time-ordered component: a transport lemma for cubic tags with bounded query depth analogous to the quadratic-tag lemma used for cubics.

## Sources

- Sebastian Ben Daniel (2026), *Causal distance: comparing randomized computations that must be matched in time* ([arXiv:2612.12703v1](https://arxiv.org/abs/2612.12703)), Section 6.4 and Section 7, Problem 5 (`pr:degree`).
- Sebastian Ben Daniel (2026), *The complexity of causal distance between randomized computations* ([arXiv:2612.12708v1](https://arxiv.org/abs/2612.12708)).
