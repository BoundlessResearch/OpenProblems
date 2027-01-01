# Square-Root Dynamic-Oracle Regret with Polynomial Graph-Size Dependence in Learning Restless Network Matchings

## Question

1. **Polynomial-Size $\tilde{O}(\sqrt{T})$ Dynamic-Oracle Regret**: Determine whether there exists an online learning algorithm $\pi$ for restless matchings over arbitrary bipartite graphs $G = (U, V, E)$ (under uniform positivity $\eta_{\min} > 0$ and contraction $\rho < 1$) that achieves expected dynamic-oracle regret
   $$\mathrm{Reg}_T(\pi) = \tilde{O}\!\left( \mathrm{poly}(|E|, S, (1 - \rho)^{-1}, \eta_{\min}^{-1}) \cdot \sqrt{T} \right),$$
   or prove an information-theoretic lower bound showing that $\Omega(T^{2/3})$ regret (or super-polynomial dependence on $|E|$) is unavoidable under matching-only partial observations.
2. **Computationally Efficient $\alpha$-Approximation with $\tilde{O}(\sqrt{T})$ Regret**: Determine whether a polynomial-time learner can simultaneously improve the $1/3$-approximation factor of Balanced-Price Matching (for persistent-redraw or general contracting chains) and reduce the additive regret term from $\tilde{O}(T^{2/3})$ to $\tilde{O}(\sqrt{T})$.

## Known

In multi-user network resource allocation, a scheduler repeatedly assigns users to communication channels whose independent Markov states continue evolving even when unobserved (a restless matching problem over a bipartite graph). Krishnamachari and Wijewardena (2026) introduced Cyclic-Cover Match (CCM), which plays edge-covering matchings to estimate per-edge Markov transition laws and plans assignments against a dynamic oracle that knows the transition laws while observing only selected edges.

Under uniform positivity and one-step contraction ($\rho < 1$), CCM with exact planning achieves expected dynamic-oracle regret $\tilde{O}(T^{2/3})$ over horizon $T$ with polynomial statistical dependence on graph size $|E|$. Coupled with Balanced-Price Matching (BPM) for persistent-redraw chains, CCM-BPM achieves at least $1/3$ of the dynamic optimum minus $\tilde{O}(T^{2/3})$ in polynomial planning time (earning $76.8\%$ of a finite-horizon LP upper bound on a heterogeneous 24-edge instance). However, CCM's explore-then-commit / fixed-cover structure balances $q$ exploration samples per edge against an exploitation error of order $T / \sqrt{q}$, capping regret at $\tilde{O}(T^{2/3})$. Achieving $\tilde{O}(\sqrt{T})$ dynamic-oracle regret without incurring exponential statistical dependence on graph size remains open.

Primary source open-problem statement: "Whether this is possible with polynomial statistical dependence on graph size remains open."

## Sources

- [Learning Restless Matchings: Dynamic-Oracle Regret and Efficient Approximation (arXiv:2612.47885)](https://arxiv.org/abs/2612.47885)
