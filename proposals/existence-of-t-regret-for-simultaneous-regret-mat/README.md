# Existence of Ω(√T) Regret for Simultaneous Regret Matching+ in Finite Potential Games

## Question

Can simultaneous-update Regret Matching+ ($\mathrm{RM}^+$)—starting from $\vec{r}_i^{(0)} = \vec{0}$ and an initial strategy $\vec{x}_i^{(1)} \in \Delta(\mathcal{A}_i)$ with updates $\vec{r}_i^{(t)} = \big[\vec{r}_i^{(t-1)} + \vec{u}_i(\vec{x}_{-i}^{(t)}) - \langle \vec{x}_i^{(t)}, \vec{u}_i(\vec{x}_{-i}^{(t)}) \rangle \vec{1}\big]^+$ and $\vec{x}_i^{(t+1)} = \vec{r}_i^{(t)} / \|\vec{r}_i^{(t)}\|_1$ when $\vec{r}_i^{(t)} \ne \vec{0}$—experience $\Omega(\sqrt{T})$ individual regret for some player in a finite exact potential game with utilities in $[0,1]$?

## Known

From the source abstract (arXiv:2510.17067):

> "Regret matching (RM) -- and its modern variants -- is a foundational online algorithm that has been at the heart of many AI breakthrough results in solving benchmark zero-sum games, such as poker."


- Anagnostides, Tewolde, Zhang, Panageas, Conitzer, and Sandholm (`arXiv:2510.17067v2`, Section 3 and Section 5) proved that $\mathrm{RM}^+$ converges to $\epsilon$-Nash equilibria in polynomial time in potential games (whereas vanilla $\mathrm{RM}$ can be exponentially slow) and posed whether $\mathrm{RM}^+$, with or without alternation, can experience $\Omega(\sqrt{T})$ regret in potential games—matching the worst-case $O(\sqrt{mT})$ upper bound—noting that constant regret would improve the Nash convergence rate to $O(T^{-1/2})$.
- Under **alternating** updates, the question is settled in the negative ($O(1)$ regret always holds): by the elementary one-step $\mathrm{RM}^+$ identity $\|r'\|_2^2 - \|r\|_2^2 = 2\|r'\|_1 \langle x' - x, u \rangle - \|r' - r\|_2^2$ together with monotonicity $\|r'\|_2 \ge \|r\|_2$ and $\|r'\|_1 \le \sqrt{m}\|r'\|_2$, one obtains $\|r'\|_2 - \|r\|_2 \le 2\sqrt{m}\bigl(\Phi(x', x_{-i}) - \Phi(x, x_{-i})\bigr)$, which telescopes across alternating updates in any bounded exact potential game to $\sum_i \|r_i^{(T)}\|_2 \le 2\sqrt{m}\,\Phi_{\max} = O(1)$ (also derived in `arXiv:2608.17417v1`, later administratively withdrawn on 24 Sep 2026 for unverifiable authorship/affiliation, and discussed in `arXiv:2610.21970v1`).
- In **simultaneous** play (`without alternation`), the potential telescoping does not apply directly across concurrent player updates, and whether $\Omega(\sqrt{T})$ regret can occur (or whether simultaneous $\mathrm{RM}^+$ also enjoys $o(\sqrt{T})$ or $O(1)$ regret) remains open as of December 2026 (Farina et al. showed $\Omega(\sqrt{T})$ regret only in zero-sum games, while recent 2026 analyses such as `arXiv:2611.02521v1` and `arXiv:2611.36410v1` focus on alternating or predictive variants).

## Sources

- Ioannis Anagnostides, Emanuel Tewolde, Brian Hu Zhang, Ioannis Panageas, Vincent Conitzer, and Tuomas Sandholm (2026), *Convergence of Regret Matching in Potential Games and Constrained Optimization*, ICLR 2026 ([arXiv:2510.17067v2](https://arxiv.org/abs/2510.17067)), Section 3 and Section 5.
- Boning Li and Longbo Huang (2026), *Why Alternation Speeds Up Counterfactual Regret Minimization?* ([arXiv:2610.21970v1](https://arxiv.org/abs/2610.21970)).
