# Is Polynomial-Time Local Planning Possible in MDPs under Linear Realizability of V*?

## Question

Consider local planning with a generative simulator in a finite-horizon (horizon $H$) or discounted Markov Decision Process (MDP) with $A$ actions, bounded rewards in $[0, 1]$, and a $d$-dimensional state feature map $\varphi : \mathcal{S} \to \mathbb{R}^d$ (with $\|\varphi(s)\|_2 \le 1$) under which the optimal state-value function $V^*$ is linearly realizable: there exists $\theta^* \in \mathbb{R}^d$ with $\|\theta^*\|_2 \le B$ such that $V^*(s) = \langle \varphi(s), \theta^* \rangle$ for all $s \in \mathcal{S}$.

Weisz, Amortila, Janzer, Abbasi-Yadkori, Jiang, and Szepesvári (COLT 2021) introduced `TensorPlan`, achieving polynomial query complexity $\mathrm{poly}(d, H, B, 1/\delta, \log(1/\zeta))$ for constant action count $A$ (specifically $\tilde{O}((dH/\delta)^A)$ queries) to find a $\delta$-optimal policy, while leaving its computational complexity open. Subsequent work by Kane, Liu, Lovett, and Mahajan (COLT 2022) and Kane, Liu, Lovett, Mahajan, Szepesvári, and Weisz (COLT 2023) established conditional superpolynomial and exponential computational lower bounds for general stochastic-reward MDPs under $\mathrm{NP} \neq \mathrm{RP}$ and the randomized Exponential Time Hypothesis (rETH), even with deterministic transitions and $A = 2$ actions.

What remains open is the exact computational boundary of local planning under linear $V^*$-realizability (for constant action count $A$, e.g., $A = 2$):
1. In the **deterministic-transition, deterministic-reward** regime (where the COLT 2022/2023 stochastic-reward reductions do not apply), does there exist a polynomial-time local planning algorithm with runtime $\mathrm{poly}(d, H, B, 1/\delta)$, or is this noiseless regime also computationally hard?
2. For general stochastic-reward MDPs under linear $V^*$-realizability, can the conditional $\mathrm{NP} \neq \mathrm{RP}$ / rETH lower bounds be strengthened to unconditional oracle/computational separations or tightened to match the $\exp(\tilde{O}(\min(d, \sqrt{H})))$ upper bound?

> "This is the first algorithm to give a polynomial query complexity guarantee using only linear-realizability of a single competing value function. Whether the computation cost is similarly bounded remains an interesting open question. We also extend the upper bound to the near-realizable case and to the infinite-horizon discounted MDP setup."
> — Gellért Weisz, Philip Amortila, Barnabás Janzer, Yasin Abbasi-Yadkori, Nan Jiang, and Csaba Szepesvári, *On Query-efficient Planning in MDPs under Linear Realizability of the Optimal State-value Function* (COLT 2021, `arXiv:2102.02049`, Abstract).

*(Staged prose-only: specifying computational hardness vs. polynomial-time solvability for interactive simulator-oracle MDP local planning with continuous $\mathbb{R}^d$ feature maps and bounded-norm realizability over arbitrary state spaces requires interactive real-valued oracle complexity infrastructure not cleanly expressible in Mathlib.)*

## Known

From the primary source abstract (arXiv:2102.02049):

> "We consider local planning in fixed-horizon MDPs with a generative model under the assumption that the optimal value function lies close to the span of a feature map."

- **Query-efficient planning (COLT 2021 & JMLR 2023)**: Weisz, Amortila, Janzer, Abbasi-Yadkori, Jiang, and Szepesvári (`arXiv:2102.02049`, COLT 2021) and Weisz, Szepesvári, and György (`arXiv:2110.02195`, JMLR 2023) showed that `TensorPlan` achieves query complexity polynomial in $(d, H, B, 1/\delta)$ for any fixed action count $A$, and proved a matching query lower bound showing exponential dependence on $\min(d, A)$ when $A$ grows.
- **Conditional computational hardness under $\mathrm{NP} \neq \mathrm{RP}$ (COLT 2022)**: Daniel Kane, Sihan Liu, Shachar Lovett, and Gaurav Mahajan (*Computational-Statistical Gaps in Reinforcement Learning*, COLT 2022, `arXiv:2202.05444`) proved that even for deterministic transitions with stochastic rewards and $A = 2$ actions, finding an $\epsilon$-optimal policy under linear realizability requires superpolynomial computation time unless $\mathrm{NP} = \mathrm{RP}$.
- **Conditional exponential hardness under rETH (COLT 2023)**: Daniel Kane, Sihan Liu, Shachar Lovett, Gaurav Mahajan, Csaba Szepesvári, and Gellért Weisz (*Exponential Hardness of Reinforcement Learning with Linear Function Approximation*, COLT 2023, `arXiv:2302.12940`) strengthened this to exponential computational lower bounds under the randomized Exponential Time Hypothesis (rETH), nearly matching the $\exp(\tilde{O}(\min(d, \sqrt{H})))$ upper bound.
- **Remaining open regimes**: Resolving whether deterministic-transition, deterministic-reward local planning under linear $V^*$-realizability admits a polynomial-time algorithm, as well as establishing unconditional computational-statistical separations or closing the remaining exponent gap, remains open.

## Sources

- Gellért Weisz, Philip Amortila, Barnabás Janzer, Yasin Abbasi-Yadkori, Nan Jiang, and Csaba Szepesvári, *On Query-efficient Planning in MDPs under Linear Realizability of the Optimal State-value Function*, COLT 2021, `arXiv:2102.02049` [cs.LG], https://arxiv.org/abs/2102.02049.
- Gellért Weisz, Csaba Szepesvári, and András György, *TensorPlan and the Few Actions Lower Bound for Planning in MDPs under Linear Realizability of Optimal Value Functions*, JMLR 2023, `arXiv:2110.02195` [cs.LG], https://arxiv.org/abs/2110.02195.
- Daniel Kane, Sihan Liu, Shachar Lovett, and Gaurav Mahajan, *Computational-Statistical Gaps in Reinforcement Learning*, COLT 2022, `arXiv:2202.05444` [cs.LG], https://arxiv.org/abs/2202.05444.
- Daniel Kane, Sihan Liu, Shachar Lovett, Gaurav Mahajan, Csaba Szepesvári, and Gellért Weisz, *Exponential Hardness of Reinforcement Learning with Linear Function Approximation*, COLT 2023, `arXiv:2302.12940` [cs.LG], https://arxiv.org/abs/2302.12940.
