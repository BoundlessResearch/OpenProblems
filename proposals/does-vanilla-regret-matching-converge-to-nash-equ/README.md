# Does vanilla regret matching converge to Nash equilibria in finite potential games?

## Question

Consider a finite $P$-player exact potential game with $P\ge2$ players and $A\ge2$ actions each. Run vanilla regret matching from the uniform strategy profile: each player keeps cumulative regrets $R_t(p,a)$ updated by $u_p(a,x^t_{-p})-u_p(x^t)$ and plays $x_{t+1}(p,a)\propto\max(0,R_t(p,a))$ (resetting to uniform when all regrets are nonpositive). Does the iterate sequence $x_t$ converge to the set of Nash equilibria, i.e. does the Nash gap satisfy $\mathrm{nashGap}(x_t)\to0$ as $t\to\infty$?

## Known

Anagnostides, Tewolde, Zhang, Panageas, Conitzer and Sandholm (arXiv:2510.17067, ICLR 2026) write: "whether regret matching converges to Nash equilibria in potential games has been an open problem for two decades." They prove that RM$^+$ reaches an $\varepsilon$-KKT point of a smooth objective over a product of simplices in $O(\varepsilon^{-4})$ iterations, and establish an exponential worst-case lower bound: vanilla RM, with or without alternation, can take exponentially many iterations to reach even a crude approximate solution in two-player potential games (so convergence to coarse correlated equilibria is exponentially faster than to Nash). This rate separation does not settle whether the last iterate of vanilla RM converges asymptotically to Nash. The follow-up arXiv:2608.17417 bounds RM$^+$ regret under alternating play in potential games but likewise does not resolve the vanilla-RM question. arXiv (including a ti:"regret matching" search) and web searches in December 2026 found no resolution.

## Sources

- [Convergence of Regret Matching in Potential Games and Constrained Optimization](https://arxiv.org/abs/2510.17067)
