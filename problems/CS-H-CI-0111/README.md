# Tight Minimax Regret Scaling in Linear Causal Bandits with Unknown Causal Graph and Unknown Stochastic Soft Interventions

## Question

Consider a linear causal bandit over an unknown directed acyclic graph $\mathcal{G}$ with $N$ nodes, maximum in-degree $d$, and maximum causal path length $L$, where the learner selects among unknown stochastic soft interventions of bounded intervention power $R$ over horizon $T$. Yan and Tajer (arXiv:2411.02383v1) prove an upper bound on cumulative regret of $\tilde{\mathcal{O}}\bigl((cd)^{L-1/2}\sqrt{T} + d + RN\bigr)$ for a constant $c > 1$, alongside a universal minimax lower bound of $\Omega\bigl(d^{L-3/2}\sqrt{T}\bigr)$, leaving both a polynomial factor-$d$ gap and an exponential base gap $c^{L-1/2}$ between the best known upper and lower bounds. Close this minimax gap by either: (1) designing a computationally tractable algorithm achieving cumulative regret $\tilde{\mathcal{O}}\bigl(d^{L-3/2}\sqrt{T} + \mathrm{poly}(N, d, R)\bigr)$ without the exponential $c^{L-1/2}$ inflation; or (2) proving a strictly stronger information-theoretic lower bound showing that simultaneous graph uncertainty and soft-intervention estimation fundamentally incur an extra factor in $d$ or $c^L$.

## Known

Adaptive experimental design in genomics, drug discovery, and closed-loop physical sciences increasingly relies on soft interventions over unknown causal structures rather than hard do-interventions on known DAGs. Yan and Tajer (arXiv:2411.02383v1, Nov 2024) establish the first general upper and lower regret bounds for linear causal bandits with both unknown graph and unknown soft interventions, leaving the exponential $c^{L-1/2}$ and factor-$d$ minimax gap unresolved.

## Sources

- [Linear Causal Bandits: Unknown Graph and Soft Interventions (arXiv:2411.02383)](https://arxiv.org/abs/2411.02383)
