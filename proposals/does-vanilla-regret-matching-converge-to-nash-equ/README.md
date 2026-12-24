# Does vanilla regret matching converge to Nash equilibria in finite potential games?

## Question

Consider a finite $P$-player exact potential game with $P\ge2$ players and an equal number $A\ge2$ of actions per player. Run **simultaneous** vanilla regret matching starting from the **uniform** strategy profile with **zero initial regrets** ($R_0(p,a)=0$): at each round $t$, every player updates cumulative regrets $R_{t+1}(p,a) = R_t(p,a) + u_p(a,x^t_{-p}) - u_p(x^t)$ using full expected payoffs and plays $x_{t+1}(p,a) \propto \max(0, R_{t+1}(p,a))$, falling back to the uniform distribution whenever $\sum_{a'} \max(0, R_{t+1}(p,a')) = 0$ (distinct from alternating updates). Does the **last-iterate** sequence $x_t$ always converge to the set of Nash equilibria, i.e., does the Nash gap satisfy $\mathrm{nashGap}(x_t) \to 0$ as $t \to \infty$?

## Known

Anagnostides, Tewolde, Zhang, Panageas, Conitzer, and Sandholm (`arXiv:2510.17067`, ICLR 2026) write: *"whether regret matching converges to Nash equilibria in potential games has been an open problem for two decades."* They prove that $\mathrm{RM}^+$ reaches an $\varepsilon$-KKT point of a smooth objective over a product of simplices in $O(\varepsilon^{-4})$ iterations, and establish an exponential worst-case lower bound: vanilla RM, with or without alternation, can take exponentially many iterations to reach even a crude approximate solution in two-player potential games (so convergence to coarse correlated equilibria is exponentially faster than to Nash). That rate separation did not settle asymptotic last-iterate convergence.

Very recently, an unrefereed December 18, 2026 preprint by Lin, Qian, Shi, and Li ("Does Regret Matching Converge in Potential Games?", `arXiv:2612.30801v1`) claimed to resolve both simultaneous and alternating vanilla RM on finite exact potential games with full expected payoffs and zero initial regrets: their **Theorem 1(iii)** constructs a finite binary-action common-payoff game (payoffs in $[0,1]$, at least $4$ players) for which simultaneous vanilla RM from uniform play and zero initial regrets is claimed to satisfy $\inf_{t \ge 0} G_t > 0$ (which would refute the simultaneous statement formalized in `Goal` if confirmed, as the nonpositive-regret tie-breaking rules coincide along trajectories from uniform play and zero regrets), while their **Theorem 1(i)** claims point convergence to a single Nash equilibrium under alternating updates. Because `arXiv:2612.30801v1` is a brand-new unrefereed preprint awaiting independent verification and peer review, the status is tracked here as open pending confirmation.

## Sources

- [Convergence of Regret Matching in Potential Games and Constrained Optimization (arXiv:2510.17067)](https://arxiv.org/abs/2510.17067)
- [Does Regret Matching Converge in Potential Games? (arXiv:2612.30801v1, Dec 2026 preprint)](https://arxiv.org/abs/2612.30801)
