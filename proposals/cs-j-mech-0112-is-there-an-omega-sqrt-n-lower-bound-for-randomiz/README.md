# Is there an $\Omega(\sqrt n)$ lower bound for randomized strategyproof minimum-utility obnoxious facility location?

## Question

In strategic obnoxious facility location on $[0,1]$, $n$ agents have private locations $x_1,\dots,x_n\in[0,1]$ and want the facility $y\in[0,1]$ far away, with utility $|x_i-y|$; under the minimum-utility (egalitarian) objective the social value is $\min_i|x_i-y|$. A randomized mechanism maps each reported profile to a distribution over $[0,1]$ and is strategyproof if no agent can increase their expected distance by misreporting. Is there a constant $c>0$ such that for all large $n$ every randomized strategyproof mechanism has worst-case approximation ratio at least $c\sqrt n$?

## Known

Chan, Lin and Wang (Improved Randomized Approximations for Strategic Obnoxious Facility Location, ISAAC 2026 / arXiv:2609.07261, Section 5) write: “For minimum utility, the true asymptotic order remains far from settled: while we suspect that an $\Omega(\sqrt n)$ lower bound may hold, our current techniques only prove a constant lower bound.” Feigenbaum, Li, Sethuraman, Wang and Zou (JAAMAS 2020) showed no deterministic strategyproof mechanism has bounded ratio for minimum utility and proved a randomized lower bound of $3/2$. Chan, Lin and Wang improved the upper bound to $\sqrt n+O(1)$ via an endpoint-augmented uniform mechanism and the lower bound to $2$. The question is still open: the same authors' AAMAS 2026 follow-up (arXiv:2512.18620) gives an $O(\sqrt n)$ upper bound and only constant lower bounds (limit $3/2$; about $1.026$ at $n=2$), explicitly acknowledging the gap. Site facility-location entries CS-J-MECH-0035/0085 and CS-E-DM-0008 concern standard (distance-minimizing) facility location, not the obnoxious/min-utility setting. The Lean statement models a randomized mechanism as a positive normalized linear expectation functional on $C([0,1],\mathbb{R})$ (`ContinuousMap (Set.Icc (0 : ℝ) 1) ℝ`), which by the Riesz–Markov–Kakutani theorem is in exact bijection with Borel probability measures on $[0,1]$.

## Sources

- [Improved Randomized Approximations for Strategic Obnoxious Facility Location](https://arxiv.org/abs/2609.07261)
- [Obnoxious Facility Location Problems: Strategyproof Mechanisms Optimizing $L_p$-Aggregated Utilities and Costs](https://arxiv.org/abs/2512.18620)
