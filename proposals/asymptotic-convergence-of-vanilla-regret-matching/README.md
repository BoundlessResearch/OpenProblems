# Asymptotic Convergence of Vanilla Regret Matching Under Alternating Updates in Potential Games

## Question

Does vanilla Regret Matching ($\mathsf{RM}$, without nonnegative regret truncation) asymptotically converge in last iterate to the set of Nash equilibria—that is, for every finite exact potential game, every valid initial mixed strategy profile $x^{(0)} \in \prod_{i=1}^n \Delta(\mathcal{A}_i)$ with zero initial cumulative regrets $R_i^{(0)} = \vec{0}$, and every $\varepsilon > 0$, is $x^{(t)}$ an $\varepsilon$-Nash equilibrium for all sufficiently large $t$—when players execute round-robin alternating updates?

## Known

- In *Convergence of Regret Matching in Potential Games and Constrained Optimization* (`arXiv:2510.17067v2`, 2025), Anagnostides, Tewolde, Zhang, Panageas, Conitzer, and Sandholm proved that Regret Matching$^+$ ($\mathsf{RM}^+$), which truncates negative cumulative regrets to zero at each round, converges to $\varepsilon$-Nash equilibria in $O(1/\varepsilon^4)$ rounds under alternating updates and $O(1/\varepsilon^8)$ rounds in general product-simplex constrained optimization (including simultaneous updates), improving to $O(1/\varepsilon^2)$ under geometric discounting.
- For vanilla $\mathsf{RM}$, the same authors established an exponential separation even in two-player $m \times m$ identical-interest games (Section 4): both simultaneous and alternating $\mathsf{RM}$ can require $m^{\Omega(m)}$ iterations to reach a $1/(2m)$-Nash equilibrium (and $\exp(\Omega(1/\varepsilon))$ rounds for an $\varepsilon$-Nash equilibrium).
- Unlike $\mathsf{RM}^+$, vanilla $\mathsf{RM}$ satisfies only a *conditional* one-step potential improvement (Section 3.1): progress proportional to the squared best-response gap is guaranteed only when a best-response action already has nonnegative cumulative regret, leaving open whether alternating $\mathsf{RM}$ always converges asymptotically (Section 5).
- Subsequent 2026 papers analyzed $\mathsf{RM}^+$ and predictive/alternating variants—including alternating predictive $\mathsf{RM}^+$ (`arXiv:2611.02521v1`) and single-call scale-invariant $\mathsf{RM}$ (`arXiv:2611.36410v1`) in two-player zero-sum games, and a self-bounding $\mathsf{RM}^+$ manuscript (`arXiv:2608.17417v3`, later withdrawn)—while asymptotic convergence of vanilla alternating $\mathsf{RM}$ in general potential games remains open.

In the primary source ([arXiv:2510.17067](https://arxiv.org/abs/2510.17067)), the authors state verbatim: "For example, whether regret matching converges to Nash equilibria in potential games has been an open problem for two decades."

## Sources

- Ioannis Anagnostides, Emanuel Tewolde, Brian Hu Zhang, Ioannis Panageas, Vincent Conitzer, and Tuomas Sandholm (2025), *Convergence of Regret Matching in Potential Games and Constrained Optimization* ([arXiv:2510.17067v2](https://arxiv.org/abs/2510.17067)), Sections 2, 3, 4, and 5.
- Anh Duc Nguyen, Ioannis Anagnostides, Brian Hu Zhang, and Tuomas Sandholm (2026), *On the Convergence of Alternating Regret Matching Algorithms* ([arXiv:2611.02521v1](https://arxiv.org/abs/2611.02521)).
- Pahan Dewasurendra and Subhashini Jayawardhana (2026), *Self-Bounding Regret Matching+ in Potential Games and Product-Simplex Optimization* ([arXiv:2608.17417v3](https://arxiv.org/abs/2608.17417)).
