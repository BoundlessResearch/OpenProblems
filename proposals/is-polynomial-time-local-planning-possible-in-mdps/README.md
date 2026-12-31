# Is Polynomial-Time Local Planning Possible in MDPs under Linear Realizability of V*?

## Question

Consider local planning with a generative simulator in a finite-horizon (horizon $H$) or discounted Markov Decision Process (MDP) with $A$ actions, bounded rewards in $[0, 1]$, and a $d$-dimensional state feature map $\varphi : \mathcal{S} \to \mathbb{R}^d$ (with $\|\varphi(s)\|_2 \le 1$) under which the optimal state-value function $V^*$ is linearly realizable: there exists $\theta^* \in \mathbb{R}^d$ with $\|\theta^*\|_2 \le B$ such that $V^*(s) = \langle \varphi(s), \theta^* \rangle$ for all $s \in \mathcal{S}$.

Weisz, Amortila, Janzer, Abbasi-Yadkori, Jiang, and Szepesvári introduced the `TensorPlan` algorithm, which achieves polynomial query complexity $\mathrm{poly}(d, H, B, 1/\delta, \log(1/\zeta))$ for constant action count $A$ (specifically $\tilde{O}((dH/\delta)^A)$ queries) to find a $\delta$-optimal policy. However, `TensorPlan` solves a non-convex multilinear/polynomial hypothesis-elimination problem whose naive implementation takes exponential time in $d$.

Does there exist a local planning algorithm under linear $V^*$-realizability (for constant action count $A$, e.g., $A = 2$) whose **computational complexity** (runtime), as well as query complexity, is bounded by $\mathrm{poly}(d, H, B, 1/\delta)$? Or is computationally efficient local planning under linear $V^*$-realizability impossible (conditionally or unconditionally)?

> "This is the first algorithm to give a polynomial query complexity guarantee using only linear-realizability of a single competing value function. Whether the computation cost is similarly bounded remains an interesting open question. We also extend the upper bound to the near-realizable case and to the infinite-horizon discounted MDP setup."
> — Gellért Weisz, Philip Amortila, Barnabás Janzer, Yasin Abbasi-Yadkori, Nan Jiang, and Csaba Szepesvári, *On Query-efficient Planning in MDPs under Linear Realizability of the Optimal State-value Function* (COLT 2021, `arXiv:2102.02049v3`, Abstract).

*(Staged prose-only: specifying computational hardness vs. polynomial-time solvability for interactive simulator-oracle MDP local planning with continuous $\mathbb{R}^d$ feature maps and bounded-norm realizability over arbitrary state spaces requires interactive real-valued oracle complexity infrastructure not cleanly expressible in Mathlib; the question is a major open problem from COLT 2021 reconfirmed open in `arXiv:2108.05533v3`.)*

## Known

From the source abstract (arXiv:2102.02049):

> "We consider local planning in fixed-horizon MDPs with a generative model under the assumption that the optimal value function lies close to the span of a feature map."


- Weisz et al. (COLT 2021, `arXiv:2102.02049v3`) proved that `TensorPlan` achieves query complexity polynomial in $(d, H, B, 1/\delta)$ for any fixed number of actions $A$, and complemented this with a query lower bound showing that exponential dependence on $\min(d, A)$ is unavoidable in general.
- For deterministic transitions, computationally efficient algorithms exist under $V^*$-realizability (e.g., linear-feasibility elimination), whereas for stochastic transitions the nonlinear rollout constraints in `TensorPlan` lead to NP-hard / semialgebraic feasibility subproblems in the worst case.
- The extended journal version (`arXiv:2108.05533v3`, updated Aug 2026) reiterates that obtaining a computationally efficient (polynomial-time) planner matching `TensorPlan`'s query complexity for constant $A$ under linear $V^*$-realizability remains open.

## Sources

- Gellért Weisz, Philip Amortila, Barnabás Janzer, Yasin Abbasi-Yadkori, Nan Jiang, and Csaba Szepesvári, *On Query-efficient Planning in MDPs under Linear Realizability of the Optimal State-value Function*, COLT 2021, `arXiv:2102.02049v3` [cs.LG], Jul 2021, https://arxiv.org/abs/2102.02049.
- Gellért Weisz, Philip Amortila, Barnabás Janzer, Yasin Abbasi-Yadkori, Nan Jiang, and Csaba Szepesvári, *TensorPlan and the Few Actions Lower Bound for Planning in MDPs under Linear Realizability of Optimal Value Functions*, `arXiv:2108.05533v3` [cs.LG], Aug 2026, https://arxiv.org/abs/2108.05533.
